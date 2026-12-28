"""Hashes are retrieval keys. Lean checks definitional equality separately."""
import json
from .store import encode,digest

def treehash(tree):
    return digest(encode(tree).encode())

def walk(tree):
    stack=[tree]
    while stack:
        node=stack.pop()
        if not isinstance(node,list):continue
        if node and isinstance(node[0],str):yield node
        stack.extend(v for v in node if isinstance(v,list))

def subhashes(tree):
    return set(treehash(x) for x in walk(tree))

def matches(pattern,node,captures=None):
    """_ is anonymous. ?x captures a syntactically identical subtree at each occurrence."""
    if captures is None:captures={}
    # The extractor permits depth 650. Nested recursive calls through all()
    # can exceed Python's recursion limit on a valid generated signature.
    todo=[(pattern,node,False)]
    seen=set()
    while todo:
        left,right,literal=todo.pop()
        if not literal and isinstance(left,str):
            if left=='_':continue
            if left.startswith('?'):
                left=captures.setdefault(left,right)
                literal=True
        if left is right:continue
        if isinstance(left,list):
            if not isinstance(right,list) or len(left)!=len(right):return False
            # Literal captures may refer to shared DAGs. Compare a pair of
            # subexpressions just once, even if many edges lead to it.
            if literal:
                pair=id(left),id(right)
                if pair in seen:continue
                seen.add(pair)
            todo.extend((left[i],right[i],literal) for i in reversed(range(len(left))))
        elif left!=right:return False
    return True

def dag_match(db,ident,pattern,sub):
    """Check a large expression while preserving shared references."""
    (raw,)=db.execute("SELECT json_extract(extra,'$.tree_dag') FROM decl WHERE id=?",
                      (ident,)).fetchone()
    if not raw:return False
    nodes=json.loads(raw)
    # Reattach edges to the actual lists. Never unfold a DAG to a nested copy.
    arity={"forall":2,"lam":2,"app":2,"let":3,"proj":1}
    for node in nodes:
        count=arity.get(node[0],0)
        for i in range(-count,0):
            node[i]=nodes[node[i]]
    if not sub:return bool(nodes) and matches(pattern,nodes[0])
    for node in nodes:
        for part in ([node] if node[0] in arity else walk(node)):
            if matches(pattern,part):return True
    return False

def structural(db,pattern,sub=False,limit=10,label=None):
    if not isinstance(pattern,list) or not pattern:raise ValueError("Expected a tagged Lean expression array")
    from .bulk import present, ref, tree_at
    bulk=present(db)
    wild=any(x=='_' or (isinstance(x,str) and x.startswith('?')) for n in walk(pattern) for x in n)
    extra=' AND s.label=?' if label else ''
    args=[label] if label else []
    if wild:
        where="d.status='loaded' AND d.shape IS NOT NULL"
        if bulk:where+=" AND d.body IN (SELECT id FROM body WHERE format='lean')"
    elif sub:
        where='d.id IN (SELECT decl FROM subtree WHERE hash=?)'
        args.insert(0,treehash(pattern))
    else:
        try:
            fingerprint=treehash(pattern)
        except RecursionError:
            # A deep DAG may exceed the JSON encoder's stack. Packed trees
            # and their indexed shapes use this encoder at ingestion.
            if not bulk:raise
            where='0'
        else:
            where='d.shape=?'
            args.insert(0,fingerprint)
    sql=f"""SELECT d.id,d.extra FROM decl d JOIN file f ON d.body=f.body
            JOIN snapshot s ON s.id=f.snap WHERE {where}{extra}"""
    out=[]
    def hit(tree):
        return tree and any(matches(pattern,n) for n in (walk(tree) if sub else [tree]))
    for ident,info in db.execute(sql,args):
        row=json.loads(info)
        tree=tree_at(db,ident) if row.get('bulk') else row.get('tree')
        if hit(tree):
            if ident not in out:out.append(ident)
            if len(out)>=limit:break
    if bulk and len(out)<limit:
        whole_literal=not (sub or wild)
        # An indexed literal constant narrows candidates. Only the actual tree
        # matcher can accept one. All-variable patterns can require a full scan.
        anchors=sorted({ref(n[1]) for n in walk(pattern)
                        if len(n)>=2 and n[0]=='const' and isinstance(n[1],str)
                        and n[1]!='_' and not n[1].startswith('?')})
        table="bulk_refs" if anchors else "bulk_tree"
        pred="bulk_refs MATCH ?" if anchors else "1"
        params=["types : ("+" AND ".join(anchors[:16])+")"] if anchors else []
        if whole_literal:
            # The shape index covers every packed whole type. DAG-only
            # records have NULL shape and must be compared at their root.
            # Without an anchor, filter packed rows before joining decl.
            pred+=" AND d.shape IS NULL" if anchors else " AND bulk_tree.packed IS NULL"
        if label:params.append(label)
        query=f"""SELECT d.id FROM {table} CROSS JOIN decl d CROSS JOIN file f CROSS JOIN snapshot s
                  WHERE d.id={table}.rowid AND f.body=d.body AND s.id=f.snap AND {pred}{extra}"""
        for (ident,) in db.execute(query,params):
            tree=None if whole_literal else tree_at(db,ident)
            ok=hit(tree) if tree else dag_match(db,ident,pattern,sub)
            if ok and ident not in out:
                out.append(ident)
                if len(out)>=limit:break
    return out
