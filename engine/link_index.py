"""Sparse links among loaded constants in one snapshot and import group.
Cross-library calls and ambiguous names are search boundaries. Use audit for proof paths.
"""
from array import array
from collections import defaultdict
import json,sys,time
from .store import checkpoint,peak_mib

VERSION=1
TABLE="""CREATE TABLE IF NOT EXISTS proof_links(
 snap INTEGER, decl INTEGER, grp TEXT, authority REAL, incoming INTEGER, outgoing INTEGER,
 suppliers BLOB, users BLOB, PRIMARY KEY(snap,decl)) WITHOUT ROWID"""


def key(sid):
    return 'proof-links:'+str(sid)


def status(db,sid,rev):
    p=checkpoint(db,key(sid))
    return p if p.get('rev')==rev and p.get('version')==VERSION else None


def pack(seq):
    buf=array('Q',seq)
    if sys.byteorder!='little':buf.byteswap()
    return buf.tobytes()


def unpack(data):
    buf=array('Q')
    buf.frombytes(data)
    if sys.byteorder!='little':buf.byteswap()
    return buf


def ranks(offsets,dest,n):
    """Eight damped power steps on sparse local citations. No dense N x N array."""
    if not n:return []
    try:
        import numpy as np
    except ImportError:
        scores=[1.]*n
        for _ in range(8):
            out=[0.15]*n
            for i,score in enumerate(scores):
                start,end=offsets[i],offsets[i+1]
                if end==start:continue
                vote=.85*score/(end-start)
                for j in range(start,end):out[dest[j]]+=vote
            scores=out
        return scores
    targets=np.frombuffer(dest,dtype=np.uint32)
    counts=np.diff(np.asarray(offsets,dtype=np.int64))
    denom=counts.clip(min=1)
    scores=np.ones(n)
    for _ in range(8):
        scores=.15+.85*np.bincount(targets,weights=np.repeat(scores/denom,counts),minlength=n)
    return scores


def prepare(db,sid):
    started=time.monotonic()
    label,rev,meta=db.execute("SELECT label,rev,meta FROM snapshot WHERE id=? AND origin='environment'",(sid,)).fetchone()
    groups=(json.loads(meta or '{}').get('pins') or {}).get('import_groups') or {}
    by_module={m:g for g,modules in groups.items() for m in modules}
    if groups and (len(by_module)!=sum(map(len,groups.values())) or
                   set(by_module)!={m for m, in db.execute('SELECT marker FROM file WHERE snap=?',(sid,))}):
        raise ValueError('Overlapping or incomplete search import partition')
    owners=defaultdict(dict)
    ids=array('Q')
    parts=[]
    query=""" FROM file f CROSS JOIN decl d INDEXED BY bybody
              WHERE f.snap=? AND d.body=f.body AND d.status='loaded' ORDER BY f.path,d.id"""
    for ident,name,module in db.execute('SELECT d.id,d.name,f.marker'+query,(sid,)):
        group=by_module[module] if groups else ''
        local=owners[group]
        local[name]=None if name in local else len(ids)
        ids.append(ident)
        parts.append(group)
    offsets=array('Q',[0])
    dest=array('I')
    users=defaultdict(list)
    ambiguous=external=loops=0
    for i,(ident,raw) in enumerate(db.execute("SELECT d.id,json_extract(d.extra,'$.dependencies')"+query,(sid,))):
        if ids[i]!=ident:raise ValueError('Unstable loaded search rows')
        local=owners[parts[i]]
        for dep in dict.fromkeys(json.loads(raw or '[]')):
            j=local.get(dep)
            if j is None:
                if dep in local:ambiguous+=1
                else:external+=1
                continue
            if i==j:
                loops+=1
                continue
            dest.append(j)
            users[j].append(i)
        offsets.append(len(dest))
    del owners
    if len(offsets)!=len(ids)+1:raise ValueError('Search matrix changed')
    scores=ranks(offsets,dest,len(ids))
    def rows():
        for i,ident in enumerate(ids):
            before=dest[offsets[i]:offsets[i+1]]
            after=users.get(i,())
            def ordered(indices):
                return pack(ids[k] for k in sorted(indices,key=lambda k:(-scores[k],ids[k])))
            yield (sid,ident,parts[i],float(scores[i]),len(after),len(before),ordered(before),ordered(after))
    info=dict(label=label,rev=rev,version=VERSION,nodes=len(ids),edges=len(dest),
              scopes=len(set(parts)),external=external,ambiguous=ambiguous,self_loops=loops,
              method='sparse local PageRank, damping 0.85, 8 steps, sink mass discarded')
    return info,rows(),started


def install(db,sid,job):
    """Called inside the same publication transaction as the snapshot."""
    info,rows,started=job
    current=db.execute("SELECT label,rev,origin FROM snapshot WHERE id=?",(sid,)).fetchone()
    if not current or tuple(current)!=(info['label'],info['rev'],'environment'):
        raise ValueError('Search revision changed during indexing')
    db.execute(TABLE)
    db.execute("DELETE FROM proof_links WHERE snap=?",(sid,))
    db.executemany("INSERT INTO proof_links VALUES (?,?,?,?,?,?,?,?)",rows)
    info['elapsed_s']=round(time.monotonic()-started,4)
    checkpoint(db,key(sid),info)
    return info


def refresh(db,sid):
    return install(db,sid,prepare(db,sid))


def backfill(db):
    """One-time migration for installations predating the sparse index."""
    for sid,rev in list(db.execute("""SELECT id,rev FROM snapshot WHERE origin='environment'
                                 ORDER BY coalesce(json_extract(meta,'$.declarations'),0)""")):
        if status(db,sid,rev):continue
        db.execute('BEGIN')
        try:job=prepare(db,sid)
        finally:db.rollback()
        with db:
            db.execute('BEGIN IMMEDIATE')
            report=install(db,sid,job)
        print(report['label'],report['nodes'],report['edges'],report['elapsed_s'],peak_mib(),flush=True)
