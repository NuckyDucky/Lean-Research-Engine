"""Bounded comparisons of pinned proof neighborhoods. No Lean jobs."""
from collections import defaultdict
from itertools import combinations
import json

from . import name_index
from .convenience import _resolve
from .store import digest, encode

# The same declaration name can have different bodies under different imports.
# Select every row through the active file map and its exact publication.
_ROWS = """SELECT d.id,d.name,d.kind,d.shape AS type_shape,d.line,f.marker AS module,
       p.label,p.revision,p.toolchain,n.grp AS "group",d.body
       FROM decl d CROSS JOIN file f INDEXED BY filebody
       CROSS JOIN snapshot s CROSS JOIN name_publication p CROSS JOIN name_file n
       WHERE d.status='loaded' AND f.body=d.body AND f.snap=s.id AND s.origin='environment'
       AND p.label=s.label AND p.revision=s.rev AND n.pub=p.id AND n.module=f.marker
       AND n.path=f.path AND n.body=f.body """
_KINDS = ('theorem','lemma')
_NOTE = ("Discovery uses exported names and type shapes. Each path stays in one import group. "
         "A missing route may be outside the local export or the search budget. "
         "Audit each pin separately. A suggested task establishes no mathematical implication.")


def _pin(row):
    item = dict(row)
    item.pop("body")
    item["ref"] = name_index._ref(item)
    return item


def _select(engine, ident, label):
    bound = _resolve(engine,ident,label,"ident")
    params = [int(bound)]
    query = _ROWS+"AND d.id=?"
    if getattr(bound,"label",None):
        params.append(bound.label)
        query += " AND s.label=?"
    rows = engine.db.execute(query+" LIMIT 2",params).fetchall()
    if len(rows)!=1:
        raise ValueError("Select a unique current loaded occurrence. Check the appendix and its import group.")
    return _pin(rows[0])


def _peers(db, root):
    if not root["type_shape"]:
        return [],False
    rows = db.execute(_ROWS+"""AND d.shape=? AND d.kind IN ('theorem','lemma')
        AND d.name<>? AND p.toolchain IS ?
        ORDER BY (s.label=? AND n.grp IS ?) DESC,(s.label=?) DESC,d.name,s.label,n.module,d.id
        LIMIT 65""", (root["type_shape"],root["name"],root["toolchain"],
                      root["label"],root["group"],root["label"])).fetchall()
    # One representative per name. Copies of a proof in ten builds are not
    # ten independent ways to approach a problem. Accept explicit peers too.
    unique = {}
    for row in rows[:64]:
        unique.setdefault(row["name"], _pin(row))
    return list(unique.values())[:4],len(rows)>64 or len(unique)>4


def _lookup(db, pin):
    """Index a small local group once instead of probing every global homonym."""
    bodies = dict(db.execute("""SELECT n.body,n.module
        FROM name_publication p JOIN name_file n ON n.pub=p.id
        JOIN snapshot s ON s.label=p.label AND s.rev=p.revision AND s.origin='environment'
        JOIN file f ON f.snap=s.id AND f.path=n.path AND f.body=n.body AND f.marker=n.module
        WHERE p.label=? AND p.revision=? AND n.grp IS ?""",
        (pin["label"],pin["revision"],pin["group"])))
    cols = "SELECT id,name,kind,shape AS type_shape,line,body FROM decl "
    shared = {k:pin[k] for k in ("label","revision","group","toolchain")}
    def unpack(rows):
        for row in rows:
            if row["body"] in bodies:
                yield dict(row,module=bodies[row["body"]],**shared)
    found = defaultdict(list)
    count = 0
    for body in bodies:
        sql = cols+"INDEXED BY bybody WHERE body=? AND status='loaded' LIMIT ?"
        for item in unpack(db.execute(sql,(body,10001-count))):
            found[item["name"]].append(item)
            count += 1
        if count>10000:
            break
    else:
        return lambda layer:found
    # Larger exports (e.g. a whole dependency library) use indexed point reads.
    def layer_lookup(layer):
        result = defaultdict(list)
        for i in range(0,len(layer),200):
            part = layer[i:i+200]
            sql = cols+"INDEXED BY byname WHERE status='loaded' AND name IN ("+','.join('?' for _ in part)+")"
            for row in unpack(db.execute(sql,part)):
                result[row["name"]].append(row)
        return result
    return layer_lookup


def _expand(db, root, focus, depth, max_nodes, cache):
    """Walk local dependencies only. Keep external names as observed endpoints."""
    paths = {root["name"]:[root["name"]]}
    levels = [root["name"]]
    nodes, incoming, outgoing = {},defaultdict(list),{}
    boundary = {}
    truncated = False
    key = (root["label"],root["revision"],root["group"])
    if key not in cache:
        cache[key] = _lookup(db,root)
    for step in range(depth+1):
        if not levels:
            break
        lookup = cache[key](levels)
        local = []
        for name in levels:
            rows = lookup[name]
            if step==0:
                rows = [row for row in rows if row["id"]==root["id"]]
                if len(rows)!=1:
                    raise ValueError("The root no longer matches the selected publication")
            if len(rows)!=1:
                boundary[name] = "ambiguous" if rows else "outside_export"
                continue
            node = _pin(rows[0])
            nodes[name] = node
            local.append(node)
        levels = []
        for node in local:
            name = node["name"]
            raw, type_raw = db.execute("""SELECT json_extract(extra,'$.dependencies'),
                json_extract(extra,'$.type_dependencies') FROM decl WHERE id=?""",(node["id"],)).fetchone()
            deps = json.loads(raw or "null")
            types = json.loads(type_raw or "null")
            if not isinstance(deps,list) or not all(isinstance(d,str) for d in deps):
                boundary[name] = "missing_dependencies"
                continue
            unique = set(deps)
            typed = (set(types) if isinstance(types,list) and all(isinstance(d,str) for d in types)
                     and set(types)<=unique else None)
            outgoing[name] = (unique,typed)
            if step==depth:
                truncated |= bool(unique-paths.keys())
                continue
            # Explicit targets have priority within the current breadth layer.
            ordered = sorted(unique,key=lambda d:(d not in focus,typed is not None and d in typed,d))
            for child in ordered:
                if child not in paths:
                    if len(paths)>=max_nodes:
                        truncated=True
                        continue
                    paths[child] = paths[name]+[child]
                    levels.append(child)
                edge = "unknown" if typed is None else "type" if child in typed else "value_only"
                incoming[child].append((name,edge))
    return dict(root=root,paths=paths,nodes=nodes,boundary=boundary,edges=incoming,out=outgoing,
                truncated=truncated)


def _witness(graph, name):
    path = graph["paths"][name]
    node = graph["nodes"].get(name)
    incoming = graph["edges"].get(name,[])
    parent = path[-2] if len(path)>1 else None
    edge = next((e for p,e in incoming if p==parent),None)
    return dict(root=graph["root"]["ref"],path=path,edge=edge,
                ref=node["ref"] if node else None,owner=node["module"] if node else None,
                resolution=graph["boundary"].get(name,"loaded"),
                incoming_count=len(incoming),incoming=[dict(parent=p,edge=e) for p,e in incoming[:4]])


def _identity(kind, keys):
    return digest(encode(["target-v1",kind,sorted(keys)]).encode())


def _proof(graph,name):
    full,types = graph["out"].get(name,(None,None))
    return None if types is None else full-types


def _contrast(first, second, left, right):
    x,y = _proof(first,left),_proof(second,right)
    if x is None or y is None or x==y:
        return None
    def sample(g, values):
        def priority(n):
            node = g["nodes"].get(n)
            return (node is None, not node or node["kind"] not in _KINDS, n)
        items = sorted(values,key=priority)[:5]
        refs = [dict(name=n,ref=g["nodes"][n]["ref"],module=g["nodes"][n]["module"])
                for n in items if n in g["nodes"]]
        return dict(count=len(values),names=items,pinned=refs)
    return dict(shared_count=len(x&y),left_only=sample(first,x-y),right_only=sample(second,y-x))


def _pair(graphs, i, j, left, right, contrast):
    a,b = graphs[i],graphs[j]
    wa,wb = _witness(a,left),_witness(b,right)
    inspect = [wa["ref"],wb["ref"]]
    for side in ("left_only","right_only"):
        inspect.extend(p["ref"] for p in contrast[side]["pinned"][:1])
    return dict(id=_identity("compare",[wa["ref"],wb["ref"]]),kind="compare_suppliers",
                names=[left,right],witnesses=[wa,wb],proof_dependencies=contrast,
                reason="Matching exported type shapes with different value-only references.",
                task="Compare the two exact statements. Identify one different supplier, "
                     "its assumptions and whether the other proof already supplies them.",
                inspect=[dict(tool="get",arguments=dict(ident=ref,compact=True)) for ref in inspect],
                check=dict(tool="compare",arguments=dict(left=wa["ref"],right=wb["ref"])))


def _trace(graphs, name, hits, explicit):
    refs = [graphs[i]["root"]["ref"] for i in hits]
    witnesses = [_witness(graphs[i],name) for i in hits]
    kind = "shared_dependency" if len(hits)>1 else "trace_dependency"
    # When a selected name is seen on only one branch, ask for a full
    # verification on the other branches as well. No absence is inferred.
    identity = [g["root"]["ref"] for g in graphs] if explicit else refs
    return dict(id=_identity("trace",[name,*identity]),kind=kind,names=[name],witnesses=witnesses,
                reason=f"Observed on {len(hits)} of {len(graphs)} selected local walks.",
                task="Trace the last step into this name on each path. Check whether its type "
                     "or its proof is used. Flag any missing export or alternate route.",
                inspect=[dict(tool="history",arguments=dict(ident=name,appendix=True,links=True,limit=4))],
                checks=[dict(tool="audit",arguments=dict(ident=r,scope="full",require=[name],max_nodes=400000,depth=512)) for r in identity])

def _audit_focus(engine, graphs, focus):
    """One full dependency audit per selected root, with a compact matrix of observations."""
    matrix = []
    for g in graphs:
        root = g["root"]
        bound = _resolve(engine,root["ref"],root["label"],"ident")
        try:
            audit = engine.audit(bound,scope="full",require=focus,max_nodes=400000,depth=512)
        except ValueError as exc:
            audit = dict(error=str(exc)[:500])
        if (audit.get("name",root["name"])!=root["name"] or
                audit.get("revision") not in (None,root["revision"]) or
                audit.get("label",root["label"])!=root["label"]):
            raise ValueError("Focus audit disagrees with the selected root")
        complete = bool(audit.get("graph_complete") and audit.get("missing_count")==0
                        and not audit.get("truncated",True))
        cells = {}
        records = audit.get("target_paths",{}).get("targets",{})
        for name in focus:
            local = name in g["paths"]
            path = audit.get("required_paths",{}).get(name)
            rec = records.get(name,{})
            if path:
                state = "observed"
            elif local:
                state = "discrepancy" if complete else "local_only"
            else:
                state = "absent_in_graph" if complete else "unknown"
            parents = rec.get("incoming",[])
            cells[name] = dict(state=state,local=local,path=path,owner=rec.get("owner"),
                               resolution=rec.get("resolution"),incoming_count=rec.get("incoming_count"),
                               incoming=[dict(parent=p["parent"],edge=p.get("edge","unknown"),
                                              owner=p.get("owner")) for p in parents[:5]],
                               partial=bool(len(parents)>5 or rec.get("output_truncated") or
                                            rec.get("traversal_truncated")))
        matrix.append(dict(root=root["ref"],complete=complete,error=audit.get("error"),
                           missing_count=audit.get("missing_count"),truncated=audit.get("truncated"),
                           graph_sha256=audit.get("graph_sha256"),targets=cells))
    return matrix


def _focused(graphs, name, matrix):
    hits = [i for i,g in enumerate(graphs) if name in g["paths"]]
    if not matrix:
        return _trace(graphs,name,hits,True) if hits else None
    observed = [i for i,m in enumerate(matrix) if m["targets"][name]["state"]=="observed"]
    if not hits and not observed:
        return None
    task = _trace(graphs,name,hits,True)
    task["kind"] = "shared_dependency" if len(set(hits+observed))>1 else "trace_dependency"
    task["reason"] = (f"Local walks reached this name on {len(hits)} of {len(graphs)} branches. "
                      f"Full audits reported paths on {len(observed)}. Check focus_matrix for coverage.")
    for i in observed:
        if i in hits:
            continue
        m = matrix[i]
        item = m["targets"][name]
        path = item["path"]
        parent = path[-2] if len(path)>1 else None
        edge = next((p["edge"] for p in item["incoming"] if p["parent"]==parent),"unknown")
        task["witnesses"].append(dict(root=m["root"],path=path,edge=edge,ref=None,owner=item["owner"],
                                      resolution="audit_path",incoming_count=item["incoming_count"],
                                      incoming=item["incoming"]))
    return task


def _recommend(graphs, focus, matrix):
    proposals = []
    unseen = []
    for name in focus:
        task = _focused(graphs,name,matrix)
        if task:
            proposals.append(task)
        else:
            unseen.append(name)
    # Compare divergent branches of the same shape. Avoid quadratic work on
    # ubiquitous shapes and avoid recommending the same endpoint repeatedly.
    roots = {g["root"]["name"] for g in graphs}
    byshape = []
    common = defaultdict(list)
    for i,g in enumerate(graphs):
        index = defaultdict(list)
        for n,item in g["nodes"].items():
            if item["kind"] in _KINDS:
                if item["type_shape"]:
                    index[item["type_shape"]].append(n)
                if n not in roots and n not in focus:
                    common[n].append(i)
        byshape.append(index)
    pairs = []
    capped = False
    for i,j in combinations(range(len(graphs)),2):
        a,b = graphs[i],graphs[j]
        budget = 256
        for shape,x in byshape[i].items():
            y = byshape[j].get(shape)
            if not y:
                continue
            left = [n for n in x if n not in b["paths"] or n==a["root"]["name"]]
            right = [n for n in y if n not in a["paths"] or n==b["root"]["name"]]
            if not (left and right):
                continue
            capped |= len(left)>8 or len(right)>8
            for u in left[:8]:
                for v in right[:8]:
                    if budget<=0:
                        capped = True
                        break
                    budget -= 1
                    delta = _contrast(a,b,u,v)
                    if not delta:
                        continue
                    distance = len(a["paths"][u])+len(b["paths"][v])
                    cost = delta["left_only"]["count"]+delta["right_only"]["count"]
                    rank = (u in roots or v in roots, i!=0, distance, cost, -delta["shared_count"],u,v,i,j)
                    pairs.append((rank,i,j,u,v,delta))
            if budget<=0:
                capped = True
                break
    branches, repeats, used = [],[],set()
    for _,i,j,u,v,delta in sorted(pairs):
        item = _pair(graphs,i,j,u,v,delta)
        endpoints = {w["ref"] for w in item["witnesses"]}
        (repeats if used & endpoints else branches).append(item)
        used.update(endpoints)
        if len(branches)+len(repeats)>=64:
            capped = True
            break
    def priority(n):
        hits = common[n]
        roles = [edge for i in hits for _,edge in graphs[i]["edges"].get(n,())]
        return (-len(hits), "value_only" not in roles,
                sum(len(graphs[i]["paths"][n]) for i in hits),n)
    names = sorted((n for n,hits in common.items() if len(hits)>1 or len(graphs)==1),key=priority)
    capped |= len(names)>64
    # Alternate between differing constructions and intersections, so short
    # assignments cover both forms of evidence even with a small result limit.
    for k in range(max(len(branches),min(64,len(names)))):
        if k<len(branches):
            proposals.append(branches[k])
        if k<min(len(names),64):
            proposals.append(_trace(graphs,names[k],common[names[k]],False))
    proposals.extend(repeats)
    return list({t["id"]:t for t in proposals}.values()),unseen,capped


def _list(values, key, size):
    if values is None:
        return []
    if not isinstance(values,list) or len(values)>size or not all(
            type(v) is str and v.strip() and len(v)<=1000 for v in values):
        raise ValueError(f"Pass at most {size} nonempty strings for {key}")
    return list(dict.fromkeys(v.strip() for v in values))


def plan(engine, ident, label=None, peers=None, focus=None, depth=10, max_nodes=2048, limit=5, verify_focus=False):
    from .name_log import _transaction
    from .target_queue import states
    for value,maximum,key in ((depth,20,"depth"),(max_nodes,4096,"max_nodes"),(limit,20,"limit")):
        if type(value) is not int or not 1<=value<=maximum:
            raise ValueError(f"Use {key} in 1..{maximum}")
    peers = _list(peers,"peers",4)
    focus = _list(focus,"focus",12)
    if type(verify_focus)!=bool or (verify_focus and not focus):
        raise ValueError("Use verify_focus with at least one explicit focus name")
    db = engine.db
    with _transaction(db):
        name_index._reader(db)
        root = _select(engine,ident,label)
        if peers:
            others = [_select(engine,p,None if p.startswith(("leanref-","chosen:","dated:")) else label)
                      for p in peers]
            peer_limit = False
        else:
            others,peer_limit = _peers(db,root)
        roots = {r["ref"]:r for r in [root,*others]}
        if any(r["toolchain"]!=root["toolchain"] for r in roots.values()):
            raise ValueError("Select peers from the same Lean toolchain")
        cache = {}
        graphs = [_expand(db,r,set(focus),depth,max_nodes,cache) for r in roots.values()]
        matrix = _audit_focus(engine,graphs,focus) if verify_focus else []
        proposals,unseen,capped = _recommend(graphs,focus,matrix)
        status = states(db,[t["id"] for t in proposals])
        available = [t for t in proposals if t["id"] not in status]
        for t in available:
            t["report"] = ("Return the exact references, one supplier or edge, its assumptions and "
                           "any unresolved evidence. Stop before editing or running Lean.")
        return dict(roots=[dict(g["root"],observed=len(g["paths"]),loaded=len(g["nodes"]),
                               boundary_count=len(g["boundary"]),truncated=g["truncated"],
                               ambiguous_count=list(g["boundary"].values()).count("ambiguous"))
                           for g in graphs],
                    depth=depth,max_nodes=max_nodes,peer_limit=peer_limit,candidate_limit=capped,
                    focus_matrix=matrix,focus_unseen=unseen,candidates=len(proposals),available=len(available),
                    held_or_finished=len(status),tasks=available[:limit],note=_NOTE)
