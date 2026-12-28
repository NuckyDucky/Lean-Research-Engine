"""Sparse links among loaded constants in one snapshot and import group.
Cross-library calls and ambiguous names are search boundaries. Use audit for proof paths.
"""
from array import array
from collections import defaultdict
import json,sys,time
from .store import checkpoint,digest,encode,peak_mib

VERSION=1
METHOD='sparse local PageRank, damping 0.85, 8 steps, sink mass discarded'
COUNTS=('nodes','edges','scopes','external','ambiguous','self_loops')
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


def configure_index_worker():
    """Set the default only in dedicated catalogue workers, before NumPy loads.

    Sparse ranks use repeat and bincount. On Windows an idle OpenBLAS thread
    pool otherwise charges hundreds of MiB of private commit for this process.
    Respect explicit settings and leave library callers' environments alone.
    """
    import os
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')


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


def _partition(db,sid):
    label,rev,meta=db.execute("SELECT label,rev,meta FROM snapshot WHERE id=? AND origin='environment'",(sid,)).fetchone()
    groups=(json.loads(meta or '{}').get('pins') or {}).get('import_groups') or {}
    by_module={m:g for g,modules in groups.items() for m in modules}
    if groups and (len(by_module)!=sum(map(len,groups.values())) or
                   set(by_module)!={m for m, in db.execute('SELECT marker FROM file WHERE snap=?',(sid,))}):
        raise ValueError('Overlapping or incomplete search import partition')
    return label,rev,by_module


def prepare(db,sid):
    started=time.monotonic()
    label,rev,by_module=_partition(db,sid)
    query=""" FROM file f CROSS JOIN decl d INDEXED BY bybody
              WHERE f.snap=? AND d.body=f.body AND d.status='loaded' ORDER BY f.path,d.id"""
    def scan(field):
        for ident,value,module in db.execute('SELECT d.id,'+field+',f.marker'+query,(sid,)):
            yield ident,value,by_module.get(module,'')
    counts,rows=_rank(sid,scan)
    return dict(label=label,rev=rev,version=VERSION,method=METHOD,**counts),rows,started


def _rank(sid,scan):
    """Both passes visit the same loaded declarations in file path, ID order."""
    owners=defaultdict(dict)
    ids=array('Q')
    parts=[]
    for ident,name,group in scan('d.name'):
        local=owners[group]
        local[name]=None if name in local else len(ids)
        ids.append(ident)
        parts.append(group)
    offsets=array('Q',[0])
    dest=array('I')
    users=defaultdict(list)
    ambiguous=external=loops=0
    for i,(ident,raw,group) in enumerate(scan("json_extract(d.extra,'$.dependencies')")):
        if i>=len(ids) or ids[i]!=ident or parts[i]!=group:raise ValueError('Unstable loaded search rows')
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
    counts=dict(nodes=len(ids),edges=len(dest),scopes=len(set(parts)),
                external=external,ambiguous=ambiguous,self_loops=loops)
    return counts,rows()


def install(db,sid,job):
    """Called inside the same publication transaction as the snapshot."""
    info,rows,started=job
    current=db.execute("SELECT label,rev,origin FROM snapshot WHERE id=?",(sid,)).fetchone()
    if not current or tuple(current)!=(info['label'],info['rev'],'environment'):
        raise ValueError('Search revision changed during indexing')
    db.execute(TABLE)
    db.execute("DELETE FROM proof_links WHERE snap=?",(sid,))
    db.execute("DELETE FROM state WHERE key=?",(key(sid)+':groups',))
    db.executemany("INSERT INTO proof_links VALUES (?,?,?,?,?,?,?,?)",rows)
    info['elapsed_s']=round(time.monotonic()-started,4)
    checkpoint(db,key(sid),info)
    return info


def refresh(db,sid):
    return install(db,sid,prepare(db,sid))


def _bulk_files(db,sid,by_module):
    files=defaultdict(list)
    for path,module,body,address,fmt in db.execute("""
            SELECT f.path,f.marker,f.body,b.digest,b.format
            FROM file f LEFT JOIN body b ON b.id=f.body
            WHERE f.snap=? ORDER BY f.path""",(sid,)):
        if fmt!='bulk' or not address:
            raise ValueError('Expected immutable bulk bodies for link reuse')
        files[by_module.get(module,'')].append((path,module,body,address))
    return files


def _rank_group(db,sid,group,files):
    def scan(field):
        query=("SELECT d.id,"+field+" FROM decl d INDEXED BY bybody "
               "WHERE d.body=? AND d.status='loaded' ORDER BY d.id")
        for _,_,body,_ in files:
            for ident,value in db.execute(query,(body,)):
                yield ident,value,group
    counts,rows=_rank(sid,scan)
    db.executemany("INSERT INTO proof_links VALUES (?,?,?,?,?,?,?,?)",rows)
    return counts


def _totals(groups):
    return {field:sum(g[field] for g in groups.values()) for field in COUNTS}


def _previous_groups(db,sid,label):
    # A legacy or independently refreshed index has no per-group counters.
    info=checkpoint(db,key(sid))
    cache=checkpoint(db,key(sid)+':groups')
    if (not isinstance(info,dict) or not isinstance(cache,dict) or
            info.get('version')!=VERSION or info.get('label')!=label or
            cache.get('checkpoint')!=info):
        return {}
    groups=cache.get('groups')
    if not isinstance(groups,dict) or any(
            not isinstance(g,dict) or not isinstance(g.get('signature'),str) or
            any(type(g.get(k))!=int or g[k]<0 for k in COUNTS) for g in groups.values()):
        return {}
    if _totals(groups)!={k:info.get(k) for k in COUNTS}:
        return {}
    if db.execute("SELECT count(*) FROM proof_links WHERE snap=?",(sid,)).fetchone()[0]!=info['nodes']:
        return {}
    return groups


def refresh_bulk(db,sid):
    """Publish ranks after the manifest swap, inside the caller's transaction.

    No citation, tie break or sink redistribution crosses an import group.
    Bulk bodies are immutable, so their IDs and addresses, in scan order,
    pin the exact declaration IDs, names and dependencies. Recompute a whole
    group on any change, including moving a file or adding a duplicate name.
    """
    if not db.in_transaction:
        raise ValueError('Bulk link publication requires a transaction')
    started=time.monotonic()
    label,rev,by_module=_partition(db,sid)
    files=_bulk_files(db,sid,by_module)
    # The fallback sums floating point votes in a different order.
    try:
        import numpy as np
        backend='numpy:'+np.__version__
    except ImportError:
        backend='python'
    signatures={g:digest(encode([VERSION,backend,g,items]).encode()) for g,items in files.items()}
    db.execute(TABLE)
    previous=_previous_groups(db,sid,label)
    kept={g:data for g,data in previous.items()
          if g in signatures and data['signature']==signatures[g]}
    if not kept:
        db.execute("DELETE FROM proof_links WHERE snap=?",(sid,))
    elif stale:=previous.keys()-kept.keys():
        db.execute("""DELETE FROM proof_links WHERE snap=?
                      AND grp IN (SELECT value FROM json_each(?))""",(sid,encode(sorted(stale))))
    groups=kept.copy()
    for g,items in files.items():
        if g not in kept:
            groups[g]=dict(signature=signatures[g],**_rank_group(db,sid,g,items))
    info=dict(label=label,rev=rev,version=VERSION,method=METHOD,**_totals(groups),
              elapsed_s=round(time.monotonic()-started,4))
    checkpoint(db,key(sid),info)
    checkpoint(db,key(sid)+':groups',dict(checkpoint=info,groups=groups))
    reused=_totals(kept)
    return dict(info,reused_scopes=reused['scopes'],reused_nodes=reused['nodes'])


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
