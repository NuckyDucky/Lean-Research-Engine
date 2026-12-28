"""Bounded dependency traversal. Keep independent environments separate."""
import json
import re
from collections import deque
from .search import JOIN,PROJECTION,summary
from .what_if import Loaded

DEFAULT=('propext','Classical.choice','Quot.sound')

class _Indexed(Loaded):
    """Keep a traversal in one loaded snapshot and its optional import group."""
    def __init__(self, db, root):
        super().__init__(db, root)
        groups = (root['meta'].get('pins') or {}).get('import_groups') or {}
        self.group = self.members = None
        if groups:
            modules = [m for names in groups.values() for m in names]
            owner = root['extra'].get('module')
            if owner not in modules or len(modules) != len(set(modules)):
                raise ValueError('Invalid loaded import partition')
            self.group = next(g for g, names in groups.items() if owner in names)
            self.members = set(groups[self.group])

    def _read(self, name):
        row = super()._read(name)
        if row and (self.members is None or row['module'] in self.members):
            return row

    def resolution(self, name):
        row = self.row(name)
        if row:
            return True, 'loaded' if row['dependencies'] is not None else 'missing_dependencies'
        hits = self.db.execute("""SELECT f.marker FROM decl d JOIN file f ON f.body=d.body
            JOIN snapshot s ON s.id=f.snap WHERE d.name=? AND d.status='loaded'
            AND s.label=? AND s.rev=? AND s.origin='environment' LIMIT 2""",
                               (name, self.label, self.rev)).fetchall()
        if len(hits) > 1:
            return None, 'ambiguous'
        return False, 'outside_group' if hits else 'missing'


def _last_edge(graph, parent, target, children):
    """Only a unique loaded declaration with an explicit type list can classify the edge."""
    row = graph.row(parent)
    if not row or not row['module']:
        return 'unknown'
    deps, types = row['dependencies'], row['types']
    if (not isinstance(deps, list) or not isinstance(types, list)
            or not all(isinstance(n, str) for n in deps) or not all(isinstance(n, str) for n in types)
            or set(deps) != set(children) or not set(types).issubset(deps)):
        return 'unknown'
    return 'type' if target in types else 'value_only'


def _detour(root, target, needed, adjacency, depth, budget):
    """Retry cyclic shortest prefixes in a BFS with the target removed.

    Reuse the observed adjacency. Only one secondary predecessor map is live.
    Leave one edge of the depth allowance for the final hop to the target.
    """
    if target == root:
        return {}, False, budget
    predecessor = {root: None}
    queue = deque([(root, 0)])
    bounded = False
    while queue and needed:
        parent, level = queue.popleft()
        children = adjacency.get(parent, ())
        budget -= len(children) + 1
        if budget < 0:
            return predecessor, True, budget
        for child in children:
            if child == target or child in predecessor or child not in adjacency:
                continue
            if level + 1 >= depth:
                bounded = True
                continue
            predecessor[child] = parent
            needed.discard(child)
            queue.append((child, level+1))
    return predecessor, bounded and bool(needed), budget


def _witness(parent, target, predecessors):
    path = [target]
    while parent is not None:
        if parent == target:
            return None
        path.append(parent)
        parent = predecessors[parent]
    return path[::-1]


def _target_paths(graph, root, requested, adjacency, parents, report, depth, limit):
    """Distinct last edges, including incoming edges hidden by first-discovery BFS."""
    from .store import encode
    # No reverse graph. Store at most 'limit' incoming parent references per target.
    incomplete = not report['graph_complete']
    records = {}
    for target in sorted(requested):
        present, resolution = graph.resolution(target)
        reached = target in parents
        records[target] = dict(in_graph=present, resolution=resolution, owner=(graph.owner(target) or None) if present else None,
            reachable=True if reached else None if incomplete else False,
            incoming_count=0, incoming=[], circular_count=0, traversal_truncated=report['truncated'],
            output_truncated=False)
    reached = requested.intersection(parents)
    if reached:
        for parent, children in adjacency.items():
            for target in reached.intersection(children):
                rec = records[target]
                rec['incoming_count'] += 1
                if len(rec['incoming']) < limit:
                    rec['incoming'].append(parent)
                else:
                    rec['output_truncated'] = True
    targets = {}
    output_cut, walk_cut = False, report['truncated']
    # Separate bounds on encoded previews and additional cyclic-route work.
    room, work = 16384, 8000000
    for target, rec in records.items():
        sample, rec['incoming'] = rec['incoming'], []
        overhead = len(encode({target: rec}).encode())
        if overhead > room:
            output_cut = True
            continue
        room -= overhead
        targets[target] = rec
        detour = None
        for parent in sample:
            path = _witness(parent, target, parents)
            if path is None:
                if detour is None:
                    needed = {p for p in sample if _witness(p, target, parents) is None}
                    detour, cut, work = _detour(root, target, needed, adjacency, depth, work)
                    rec['traversal_truncated'] |= cut
                if parent not in detour:
                    if not incomplete and not rec['traversal_truncated']:
                        rec['circular_count'] += 1
                    continue
                path = _witness(parent, target, detour)
            if len(path)-1 > depth:
                rec['traversal_truncated'] = True
                continue
            witness = dict(parent=parent, owner=graph.owner(parent) or None, edge='value_only', path=path)
            size = len(encode(witness).encode()) + 1
            if size > room:
                rec['output_truncated'] = True
                continue
            room -= size
            witness['edge'] = _last_edge(graph, parent, target, adjacency[parent])
            rec['incoming'].append(witness)
        del detour
        output_cut |= rec['output_truncated']
        walk_cut |= rec['traversal_truncated']
    return dict(target_count=len(requested), targets=targets, output_truncated=output_cut,
                traversal_truncated=walk_cut, complete=not incomplete and not walk_cut,
                missing_count=report['missing_count'],
                note='Incoming counts include recursive edges among reached names. Witnesses are '
                     'shortest simple paths per sampled parent. Circular counts cover sampled edges '
                     'with no simple route. Only unique loaded rows classify the final edge. '
                     'A reached name can lack an indexed declaration. Null reachability means unknown.')


def _route_side(root, graph, report, owners, adjacency):
    """Hash observed names, owners and direct dependencies. Preserve gaps explicitly."""
    from hashlib import sha256
    from .store import encode
    fingerprint = sha256(b'indexed-routes-v1\n')
    for name in sorted(owners):
        deps = sorted(set(adjacency[name])) if name in adjacency else None
        fingerprint.update(encode([name, owners[name], deps]).encode() + b'\n')
    evidence = dict(id=root['id'], name=root['name'], label=root['label'], graph_source='indexed',
                    revision=root['rev'], import_group=graph.group, module=root['extra'].get('module'),
                    toolchain=root['toolchain'], root_digest=root['digest'], observed_sha256=fingerprint.hexdigest(),
                    reached=len(owners), unowned=sum(not owner for owner in owners.values()),
                    missing_count=report['missing_count'], truncated=report['truncated'],
                    graph_complete=report['graph_complete'])
    return owners, evidence


def _routes(a, b, prefix, limit):
    """Compare whole closures before applying a filter to either endpoint's owner."""
    from bisect import insort
    from .store import encode
    left, x = a['route_side']
    right, y = b['route_side']

    def matches(owner):
        return prefix is None or (owner is not None and owner.startswith(prefix))

    def path(side, name):
        parents = side['parents']
        if name not in parents:
            return None
        return _witness(parents[name], name, parents)

    def group():
        return dict(count=0, sample=[])

    def remember(section, name):
        section['count'] += 1
        sample = section['sample']
        if len(sample) < limit or name < sample[-1]:
            insort(sample, name)
            if len(sample) > limit:
                sample.pop()

    added, removed, reassigned = group(), group(), group()
    entered = exited = 0
    for name, owner in left.items():
        if name not in right:
            if matches(owner):
                remember(removed, name)
            continue
        other = right[name]
        if owner == other or not owner or not other:
            continue
        before, after = matches(owner), matches(other)
        if before or after:
            remember(reassigned, name)
            entered += not before
            exited += not after
    for name, owner in right.items():
        if name not in left and matches(owner):
            remember(added, name)
    reassigned.update(entered_filter=entered, left_filter=exited)
    x['matched'] = sum(map(matches, left.values()))
    y['matched'] = sum(map(matches, right.values()))
    output_cut = False
    for section in (added, removed, reassigned):
        room, sample = 8192, []
        for name in section['sample']:
            entry = dict(name=name, left_owner=left.get(name), right_owner=right.get(name),
                         left_path=path(a, name), right_path=path(b, name))
            size = len(encode(entry).encode()) + 1
            if size <= room:
                room -= size
                sample.append(entry)
        cut = len(sample) < section['count']
        section.update(sample=sample, output_truncated=cut)
        output_cut |= cut
    return dict(module_prefix=prefix, left=x, right=y, added=added, removed=removed,
                reassigned=reassigned, complete=all(v['graph_complete'] and not v['unowned'] for v in (x,y)),
                traversal_truncated=x['truncated'] or y['truncated'], output_truncated=output_cut,
                note='Counts include roots. Added and removed compare reached names before filtering '
                     'by owner. Reassigned names have different known owners and match on either side. '
                     'Samples show shortest paths. Incomplete walks cannot establish absence. '
                     'Observed hashes cover only indexed names, owners and edges visited by this walk.')


def warnings(r):
    x=r['extra']
    msg=[]
    if r['status'] in ('preview','source'):msg.append('unverified source')
    if x.get('holes') or re.search(r'\b(?:sorry|admit)\b',r['statement']):msg.append('possible proof hole')
    if r['kind']=='axiom':msg.append('declared axiom')
    if x.get('preview_cut'):msg.append('truncated source')
    if x.get('tree_omitted'):msg.append('expanded expression unavailable: '+str(x['tree_omitted']))
    props=[b['type'] for b in x.get('binders',[]) if b.get('prop')]
    if props:msg.append('propositional premises present')
    if 'False' in props or re.search(r':\s*False\s*[)}]|False\s*→',r['statement']):
        msg.append('possible vacuity: False premise')
    if x.get('conclusion') in props:msg.append('conclusion appears as a premise')
    if re.search(r'\([^():]+:\s*(.+?)\)\s*:\s*\1\s*$',r['statement']):
        msg.append('possible repeated premise in source')
    return msg

class Audit:
    def audit(self,ident,allow=None,forbid=None,max_nodes=None,depth=None,limit=30,details=False,
              scope=None,require=None,module_prefix=None,suppliers=None,consumer=False,*,_comparison=False):
        if suppliers is not None:
            if any(x is not None for x in (require,allow,forbid,max_nodes,depth)) or details:
                raise ValueError('Use a separate audit for requirements, policies or traversal options')
            from .what_if import evaluate
            result=evaluate(self.db,self.get(ident),scope,suppliers,module_prefix,limit)
            if consumer:
                from .consumer import skeleton
                result['consumer']=skeleton(self.db,result)
            return result
        if consumer:
            raise ValueError('Use consumer with a supplier impact query')
        if scope not in (None,'full') or (require and scope is None):
            raise ValueError('Use scope=full for required paths')
        if module_prefix is not None and (scope!='full' or not module_prefix.strip() or len(module_prefix)>250):
            raise ValueError('Use a nonempty module_prefix with scope=full')
        if max_nodes is None:max_nodes=5000
        if depth is None:depth=64
        if min(max_nodes,depth,limit)<1:raise ValueError('Walk bounds must be positive')
        r=self.get(ident)
        extra=r['extra']
        graph=_Indexed(self.db,r)
        edge_scope=extra.get('graph')
        indexed=not edge_scope and r['status']=='loaded' and r['origin']=='environment'
        route_owners={} if _comparison and indexed else None

        def resolve(name):
            if edge_scope:
                item=self.db.execute("SELECT kind,deps FROM edges WHERE scope=? AND name=?",
                                     (edge_scope,name)).fetchone()
                if item and item[0]!='ambiguous':
                    return item[0],json.loads(item[1])
                return None
            return graph.lookup(name)
        allow=set(DEFAULT if allow is None else allow)
        forbidden=set(forbid or [])
        flags=warnings(r)
        deps=extra.get('dependencies')
        reported=extra.get('axioms')
        if 'sorryAx' in (reported or []):flags.append('sorryAx in closure')
        if reported is None:flags.append('no axiom closure on record')
        if deps is None:flags.append('no direct dependency record')
        parents={r['name']:None}
        queue=deque([(r['name'],0)])
        missing=[r['name']] if deps is None else []
        truncated=False
        adjacency={}
        axioms=set()
        while queue and deps is not None:
            n,k=queue.popleft()
            item=(r['kind'],deps) if not k else resolve(n)
            if route_owners is not None:
                route_owners[n]=graph.owner(n) or None
            if item is None:
                missing.append(n)
                continue
            kind,ds=item
            if kind=='axiom':axioms.add(n)
            adjacency[n]=ds
            for child in ds:
                if child in parents:continue
                if len(parents)>=max_nodes or k>=depth:
                    truncated=True
                    continue
                parents[child]=n
                queue.append((child,k+1))
        # Iterative DFS records back edges, including legitimate recursion in definitions.
        active=set()
        done=set()
        cycles=[]
        todo=[(r['name'],False)]
        while todo:
            n,leave=todo.pop()
            if leave:
                active.remove(n)
                done.add(n)
            elif n not in done and n in adjacency:
                active.add(n)
                todo.append((n,True))
                for child in adjacency[n]:
                    if child in active:
                        if len(cycles)<limit:cycles.append([n,child])
                    elif child not in done:todo.append((child,False))
        del done,active,todo
        def paths(names):
            hits={}
            for target in sorted(names&parents.keys()):
                path=[]
                n=target
                while n is not None:
                    path.append(n)
                    n=parents[n]
                hits[target]=path[::-1]
            return hits
        evidence=paths(forbidden)
        unknown=bool(missing or truncated or deps is None)
        if cycles:flags.append('graph back edges require interpretation')
        if evidence:flags.append('forbidden dependency reached')
        if 'sorryAx' in axioms:flags.append('proof hole reached in graph')
        if reported is not None and not unknown and axioms!=set(reported):
            flags.append('graph and reported axioms differ')
        out=dict(id=ident,name=r['name'],status=r['status'],label=r['label'],axioms=reported,
                 axiom_policy='unknown' if reported is None else
                    ('pass' if set(reported)<=allow and 'sorryAx' not in reported else 'fail'),
                 disallowed=sorted(set(reported or [])-allow),direct=(deps or [])[:limit],
                 direct_count=None if deps is None else len(deps),reached=len(parents)-1,
                 graph_complete=not unknown,missing=missing[:limit],missing_count=len(missing),
                 truncated=truncated,graph_axioms=sorted(axioms),back_edges=cycles,
                 forbidden_paths=evidence,flags=flags,
                 forbidden_status=('found' if evidence else 'unknown' if unknown else 'absent_in_graph')
                                   if forbidden else 'not_requested',
                 graph_axiom_policy=('fail' if axioms-allow or 'sorryAx' in axioms else
                                     'unknown' if unknown else 'pass'),
                 premises=[x for x in extra.get('binders',[]) if x.get('prop')])
        out.update(graph_source='indexed',revision=r['rev'])
        if indexed and not _comparison and (require or forbidden):
            out['target_paths']=_target_paths(graph, r['name'], set(require or []) | forbidden,
                adjacency, parents, out, depth, limit)
        if not unknown and indexed and not _comparison and graph.lookup(r['name']):
            from .consumer_paths import consumer_paths
            out['consumer_paths']=consumer_paths(r,graph,set(require or []),forbidden,
                                                 max_nodes,depth,limit,adjacency=adjacency)
        if module_prefix is not None:
            owners={}
            unowned=0
            for name in parents:
                mod=graph.owner(name) if not edge_scope else None
                if not mod:unowned+=1
                elif mod.startswith(module_prefix):owners.setdefault(mod,name)
            first=next(iter(owners),None)
            out['module_trace']=dict(prefix=module_prefix,count=len(owners),sample=sorted(owners)[:limit],
                first=first,example=paths({owners[first]}) if first else {},unowned=unowned,
                complete=not unknown and not unowned,
                note='Distinct module names attributed by this Lean import. Repeated names may have other owners in other builds.')
        if require:
            required=set(require)
            hits=paths(required)
            out.update(scope='full',required_paths=hits,
                       required_status='found' if required==hits.keys() else 'unknown' if unknown else 'absent_in_graph')
        if _comparison:
            out['parents']=parents
            if route_owners is not None:
                route_owners.setdefault(r['name'], graph.owner(r['name']) or None)
                out['route_side']=_route_side(r,graph,out,route_owners,adjacency)
        elif details:
            out.update(reachable=sorted(set(parents)-{r['name']}),edges=adjacency)
        graph.row.cache_clear()
        return out

    def compare(self,left,right,limit=12,max_nodes=None,depth=None,module_prefix=None):
        if module_prefix is not None and (not isinstance(module_prefix,str)
                                         or not module_prefix.strip() or len(module_prefix)>250):
            raise ValueError('Expected a nonempty module_prefix up to 250 characters')
        if type(limit) is not int or limit < 1:
            raise ValueError('Expected a positive comparison limit')
        x,y=self.get(left),self.get(right)
        a,b=(self.audit(i,details=True,max_nodes=max_nodes,depth=depth,_comparison=True) for i in [left,right])
        for record, side in ((x,a), (y,b)):
            if 'route_side' in side and (record['label'],record['rev']) != (side['label'],side['revision']):
                raise ValueError('Snapshot changed during route comparison. Recheck both pins.')
        sx,sy=(side['parents'].keys()-{side['name']} for side in (a,b))
        px,py=({z['type'] for z in t['premises']} for t in (a,b))
        def diff(u,v):
            from heapq import nsmallest
            delta = u-v
            return dict(count=len(delta),sample=nsmallest(limit,delta))
        result=dict(left=summary(x),right=summary(y),same_toolchain_pin=bool(x['toolchain']) and x['toolchain']==y['toolchain'],
                    same_printed_statement=bool(x['statement']) and x['statement']==y['statement'],
                    same_normalized_tree=bool(x['extra'].get('tree')) and x['extra']['tree']==y['extra'].get('tree'),
                    same_fingerprint=bool(x['shape']) and x['shape']==y['shape'],
                    left_axioms=a['axioms'],right_axioms=b['axioms'],only_left_dependencies=diff(sx,sy),
                    only_right_dependencies=diff(sy,sx),only_left_premises=diff(px,py),only_right_premises=diff(py,px),
                    both_graphs_complete=a['graph_complete'] and b['graph_complete'],
                    note='Structural comparison only. Check each direction with Lean in one compatible environment.')
        if 'route_side' in a and 'route_side' in b:
            result['routes'] = _routes(a,b,module_prefix,limit)
        elif module_prefix is not None:
            raise ValueError('module_prefix requires two loaded indexed environments')
        return result

    def history(self,ident,against=None,limit=20):
        x=self.get(ident)
        condition='d.name=?'
        params=[x['name']]
        if x['shape']:
            condition+=' OR d.shape=?'
            params.append(x['shape'])
        rows=self.db.execute('SELECT '+PROJECTION+',d.shape,b.digest'+JOIN+' JOIN body b ON b.id=d.body WHERE ('+
            condition+') ORDER BY s.stamp DESC LIMIT 1000',params)
        hits=[]
        for r in rows:
            if against and r['label']!=against:continue
            if r['id']==ident and r['label']==x['label'] and r['path']==x['path']:continue
            match='same_content' if x['digest']==r['digest'] and x['line']==r['line'] else (
                'same_name' if x['name']==r['name'] else 'possible_rename')
            hits.append(dict(summary(r),match=match,same_shape=bool(x['shape']) and x['shape']==r['shape']))
            if len(hits)>=limit:break
        return dict(base=summary(x),other_occurrences=hits,against=against,
                    note='Absence in an indexed snapshot is not a proof of deletion or mathematical novelty.')
