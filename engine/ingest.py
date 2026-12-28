"""Worktrees, immutable Git trees, zip archives and loaded Lean environments."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import islice
from pathlib import Path
import json
import os
import re
import subprocess
import time
import unicodedata
import zipfile
from .store import checkpoint,digest,encode,snapshot,peak_mib
from .text import words,parse,shape

# Bump when words(), shape() or the payload layout changes. Only pure lexical
# results live here. In particular no body ID, evidence or path is borrowed.
SOURCE_LEX_VERSION=1
SOURCE_LEX_LIMIT=131072
SOURCE_LEX_BYTES=1024


class _SourceLex:
    def __init__(self,db):
        self.db=db
        self.hits=self.misses=self.repairs=self.skipped=0
        self.version=SOURCE_LEX_VERSION
        self.unicode=unicodedata.unidata_version
        self.tag=f'source-lex:{self.version}:{self.unicode}'.encode()
        db.execute("""CREATE TABLE IF NOT EXISTS source_lex(
                       seq INTEGER PRIMARY KEY, slot INTEGER UNIQUE, payload BLOB NOT NULL)""")

    def _lookup(self,key):
        # FF cannot occur in UTF-8. The short lookup slot is only a hint:
        # the checksum binds all 256 input bits to the exact result bytes.
        slot=int.from_bytes(key[:8],'little',signed=True)
        row=self.db.execute("SELECT CAST(payload AS BLOB) FROM source_lex WHERE slot=?",
                            (slot,)).fetchone()
        if row:
            payload=row[0]
            raw=payload[32:]
            if sha256(key+raw).digest()==payload[:32]:
                self.hits+=1
                return raw
            self.repairs+=1
        self.misses+=1

    def _remember(self,key,raw):
        if len(raw)<=SOURCE_LEX_BYTES:
            slot=int.from_bytes(key[:8],'little',signed=True)
            self.db.execute("INSERT OR REPLACE INTO source_lex(slot,payload) VALUES (?,?)",
                            (slot,sha256(key+raw).digest()+raw))
        else:
            self.skipped+=1

    def prepare(self,name,sig,doc):
        key=sha256(b'\xff'.join((self.tag,name.encode(),sig.encode(),doc.encode()))).digest()
        raw=self._lookup(key)
        if raw is not None:
            return (raw[:32].hex() if sig else None,raw[32 if sig else 0:].decode().split('\0'))
        fingerprint=shape(sig) if sig else None
        terms=(words(name),words(sig),words(doc))
        # FTS terms consist solely of words and spaces, never NUL.
        self._remember(key,(bytes.fromhex(fingerprint) if sig else b'')+'\0'.join(terms).encode())
        return fingerprint,terms

    def loaded(self,row,shape_hash):
        """Only deterministic postings cross environments, never proof evidence."""
        from .structural import subhashes
        text=(row['name'],row['statement'],row.get('doc') or '')
        key=sha256(b'worker1:'+self.tag+encode([text,shape_hash]).encode()).digest()
        raw=self._lookup(key)
        if raw is not None:
            terms,hashes=raw.split(b'\xff',1)
            return terms.decode().split('\0'),(hashes[i:i+32].hex() for i in range(0,len(hashes),32))
        terms=tuple(map(words,text))
        hashes=subhashes(row['tree'])
        if len(hashes)*32 <= SOURCE_LEX_BYTES:
            self._remember(key,'\0'.join(terms).encode()+b'\xff'+b''.join(map(bytes.fromhex,hashes)))
        else:
            self.skipped+=1
        return terms,hashes

    def trim(self):
        # Bounded FIFO. Hits never dirty cache pages. Trim at staging commits
        # as well as publication so interrupted scans cannot grow indefinitely.
        if self.misses>self.skipped:
            self.db.execute("""DELETE FROM source_lex WHERE seq<=
                              (SELECT max(seq) FROM source_lex)-?""",(SOURCE_LEX_LIMIT,))

    def report(self,label,rev,bodies,count):
        indexed=self.hits+self.misses
        return dict(label=label,rev=rev,version=self.version,unicode=self.unicode,
                    reused_bodies=bodies,reused_declarations=count-indexed,indexed_declarations=indexed,
                    cache_hits=self.hits,cache_misses=self.misses,cache_repairs=self.repairs,
                    cache_skipped=self.skipped)


def put(db,body,record,*,lex=None,terms=None):
    line,kind,name,sig,doc,fingerprint,status,extra=record
    if lex is not None:
        fingerprint,terms=lex.prepare(name,sig,doc)
    elif terms is None:
        terms=(words(name),words(sig),words(doc))
    ident=db.execute("""INSERT INTO decl(body,line,kind,name,short,statement,doc,shape,status,extra)
        VALUES(?,?,?,?,?,?,?,?,?,?)""",(body,line,kind,name,name.split('.')[-1],sig,doc,fingerprint,
                                       status,encode(extra))).lastrowid
    db.execute("INSERT INTO terms(rowid,label,signature,doc) VALUES (?,?,?,?)",
               (ident,*terms))
    return ident

def git(root,*args):
    return subprocess.check_output(['git','--no-optional-locks','-C',str(root),*args],
                                   stderr=subprocess.PIPE).decode('utf8').strip()

def tool(text):
    return text.strip().split(':v')[-1]

def _read(root,path):
    p=(root/path).resolve()
    if not p.is_relative_to(root) or not p.is_file():
        raise ValueError(f"Outside root or missing: {p}")
    before=p.stat()
    data=p.read_bytes()
    if before.st_size!=len(data) or before.st_mtime_ns!=p.stat().st_mtime_ns:
        raise OSError(f'File changed during scan: {p}')
    return str(p),data,str(before.st_mtime_ns)

def _files(root,paths,jobs):
    if paths is None:
        def walk():
            for base,dirs,fn in os.walk(root,onerror=lambda err: (_ for _ in ()).throw(err)):
                dirs[:]=sorted(d for d in dirs if d not in {'.git','.lake','node_modules','build','.data','.venv'}
                               and not (Path(base)/d).is_symlink())
                for n in sorted(fn):
                    p=Path(base)/n
                    if n.endswith('.lean') and not p.is_symlink():
                        yield p
        paths=walk()
    it=iter(paths)
    with ThreadPoolExecutor(max_workers=max(1,min(jobs,4))) as pool:
        while batch:=list(islice(it,32)):
            yield from pool.map(lambda p:_read(root,p),batch)

def _blobs(repo,sha,paths):
    wanted=set(paths) if paths is not None else None
    entries=subprocess.check_output(['git','--no-optional-locks','-C',str(repo),'ls-tree','-rz',sha])
    with subprocess.Popen(['git','--no-optional-locks','-C',str(repo),'cat-file','--batch'],
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        try:
            for x in entries.split(b'\0'):
                if not x:continue
                info,p=x.split(b'\t',1)
                mode,kind,oid=info.split()
                name=p.decode('utf8')
                if kind!=b'blob' or mode==b'120000' or not name.endswith('.lean'):continue
                if wanted is not None:
                    if name not in wanted:continue
                    wanted.remove(name)
                proc.stdin.write(oid+b'\n')
                proc.stdin.flush()
                header=proc.stdout.readline().split()
                if header[:2]!=[oid,b'blob']:raise ValueError(f"Missing Git blob {name}")
                data=proc.stdout.read(int(header[2]))
                if proc.stdout.read(1)!=b'\n':raise OSError("Short Git read")
                yield name,data,oid.decode()
        finally:
            proc.stdin.close()
    if wanted:raise ValueError(f"Paths missing from Git snapshot: {sorted(wanted)[:4]}")

def _archive(path):
    with zipfile.ZipFile(path) as z:
        for item in z.infolist():
            if item.filename.endswith('.lean'):
                if item.file_size>64*1024**2:raise ValueError("Archive member exceeds 64 MiB")
                yield item.filename,z.read(item),str(item.CRC)

def _bound_version(worker, bindings):
    from .lean import _encode
    return digest(_encode(['source-pair-v1', worker, bindings])) if bindings else worker


def _check_pair(module, pair):
    from .lean import _sha
    for field, suffix, key in (('path', '.lean', 'source_sha256'), ('object', '.olean', 'object_sha256')):
        path = Path(pair[field])
        if (not path.is_absolute() or path.suffix != suffix or path.resolve(strict=True) != path
                or not path.is_file() or _sha(path) != pair[key]):
            raise ValueError(f"Changed or missing {suffix} for {module}")


def _bindings(result, sources, modules):
    """A trusted operator supplies the pair. The worker attests only loaded objects."""
    from .lean import _encode, _NAME
    specified = {m:sources[m] for m in modules if isinstance(sources.get(m),dict)}
    if not specified:
        return {}
    if not result.get('receipt'):
        raise ValueError("Source/object pairs require a cached extraction receipt")
    receipt = Path(result['receipt']).resolve(strict=True)
    raw = receipt.read_bytes()
    checksum = digest(raw)
    record = json.loads(raw)
    evidence = record['evidence']
    objects = evidence['objects']
    def extracted(rows):
        # This flag is derived from the caller's allowed-axiom policy after extraction.
        return [{k:v for k,v in row.items() if k!='allowed'} for row in rows]
    if (digest(_encode(evidence)) != record['checksum']
            or digest(_encode([evidence['key'],objects])) != result['fingerprint']
            or evidence['toolchain'] != result['toolchain'] or evidence['imports'] != result['imports']
            or len(evidence['results']) != 1 or len(evidence['job']['items']) != 1
            or evidence['job']['items'][0]['action'] != 'extract'
            or extracted(evidence['results'][0]['rows']) != extracted(result['rows'])):
        raise ValueError('Extraction receipt does not match the loaded declarations')
    pairs = {}
    for module, entry in specified.items():
        if (not _NAME.fullmatch(module) or module not in evidence['modules'] or
                set(entry) != {'path','source_sha256','object','object_sha256'} or
                not all(isinstance(x,str) and x for x in entry.values())):
            raise ValueError('Expected a module with explicit source and object paths and hashes')
        suffix = '/'+module.replace('.', '/')+'.olean'
        candidates = [p for p in objects if Path(p).as_posix().endswith(suffix)]
        if candidates != [entry['object']] or objects[candidates[0]] != entry['object_sha256']:
            raise ValueError('Expected exactly one matching receipt object for '+module)
        _check_pair(module, entry)
        pairs[module] = dict(entry, receipt=str(receipt), receipt_sha256=checksum,
                             basis='operator_pinned_pair')
    return pairs


def source_binding(db, label, revision, module):
    """Recheck an active, explicitly paired source, object and worker receipt."""
    from .lean import _sha
    row = db.execute("""SELECT s.meta,f.path FROM snapshot s JOIN file f ON f.snap=s.id
                        WHERE s.origin='environment' AND s.label=? AND s.rev=? AND f.marker=?""",
                     (label,revision,module)).fetchone()
    if not row:
        raise ValueError('No active publication for this module and revision')
    meta = json.loads(row[0])
    pairs = meta.get('source_bindings', {})
    pair = pairs.get(module)
    if (not pair or pair.get('basis') != 'operator_pinned_pair' or pair['path'] != row[1] or
            revision != _bound_version(meta['worker_fingerprint'], pairs)):
        raise ValueError('Missing or mismatched operator-pinned source/object pair')
    try:
        _check_pair(module, pair)
        if _sha(Path(pair['receipt'])) != pair['receipt_sha256']:
            raise ValueError('Extraction receipt changed')
    except OSError as exc:
        raise ValueError('Pinned source, object or receipt unavailable') from exc
    return pair


class Ingest:
    def index(self,root,label='local',toolchain='',paths=None,jobs=2):
        root=Path(root).resolve(strict=True)
        if root.is_file() and zipfile.is_zipfile(root):
            return self._scan(_archive(root),root,label,'','',toolchain,'zip')
        if root.is_file():paths,root=[root],root.parent
        if not toolchain and (root/'lean-toolchain').is_file():
            toolchain=tool((root/'lean-toolchain').read_text().strip())
        try:
            rev=git(root,'rev-parse','HEAD')
            branch=git(root,'branch','--show-current')
        except (OSError,subprocess.CalledProcessError):
            branch=rev=''
        return self._scan(_files(root,paths,jobs),root,label,branch,rev,toolchain,'worktree')

    def index_git(self,repo,ref,label=None,paths=None,toolchain=''):
        root=Path(repo).resolve(strict=True)
        rev=git(root,'rev-parse','--verify','--end-of-options',ref+'^{commit}')
        if not toolchain:
            try:toolchain=tool(git(root,'show',rev+':lean-toolchain'))
            except subprocess.CalledProcessError:pass
        return self._scan(_blobs(root,rev,paths),root,label or ref,ref,rev,toolchain,'git')

    def _scan(self,rows,root,label,branch,rev,toolchain,origin,before_commit=None):
        start=time.perf_counter()
        db=self.db
        n=new=0
        db.execute("DROP TABLE IF EXISTS temp.manifest")
        db.execute("CREATE TEMP TABLE manifest(path TEXT PRIMARY KEY, body INTEGER, marker TEXT)")
        with db:
            lex=_SourceLex(db)
            for path,data,marker in rows:
                key='source2:'+digest(data)
                b=db.execute("SELECT id FROM body WHERE digest=?",(key,)).fetchone()
                if not b:
                    imports,records=parse(data,fingerprint=False)
                    body=db.execute("INSERT INTO body(digest,imports,format) VALUES (?,?,'source')",
                                    (key,encode(imports))).lastrowid
                    for rec in records:put(db,body,rec,lex=lex)
                    new+=1
                else:body=b[0]
                db.execute("INSERT INTO manifest VALUES (?,?,?)",(path,body,marker))
                n+=1
                if n%128==0:
                    lex.trim()
                    db.commit()
            lex.trim()
            sid=snapshot(db,label,root,branch,rev,toolchain,origin)
            db.execute("DELETE FROM file WHERE snap=?",(sid,))
            db.execute("INSERT INTO file SELECT ?,* FROM manifest",(sid,))
            bodies,count=db.execute("""SELECT count(*),coalesce(sum(
                      (SELECT count(*) FROM decl d WHERE d.body=m.body)),0)
                      FROM (SELECT DISTINCT body FROM manifest) m""").fetchone()
            reuse=lex.report(label,rev,bodies-new,count)
            if origin=='project':
                checkpoint(db,'source-reuse:'+label,reuse)
            if before_commit is not None:
                before_commit(db,count)
        return dict(label=label,files=n,new_texts=new,declarations=count,rev=rev,source_reuse=reuse,
                    seconds=round(time.perf_counter()-start,3),peak_mib=peak_mib())

    def environment(self,result,label='lean',sources=None):
        """Accept only a trusted local worker response, never a user search result."""
        from .structural import treehash
        db=self.db
        rows=result['rows']
        bad=[r['name'] for r in rows if r['status']!='loaded']
        if bad:raise ValueError(f"Unloaded declarations: {bad[:6]}")
        groups={}
        for r in rows:groups.setdefault(r['module'],[]).append(r)
        sources = sources or {}
        pairs = _bindings(result, sources, groups)
        revision = _bound_version(result['fingerprint'], pairs)
        with db:
            lex = _SourceLex(db)
            reused = 0
            version=result['toolchain']
            m=re.search(r'Lean \(version ([^,]+)',version)
            sid=snapshot(db,label,'Lean','',revision,m[1] if m else version,'environment',
                         {'imports':result['imports'],'compiler':version,'receipt':result.get('receipt'),
                          'worker_fingerprint':result['fingerprint'],'source_bindings':pairs})
            db.execute("DELETE FROM file WHERE snap=?",(sid,))
            for module,rs in groups.items():
                key='lean:'+digest(encode([result['fingerprint'],rs]).encode())
                found=db.execute("SELECT id FROM body WHERE digest=?",(key,)).fetchone()
                if found:
                    body=found[0]
                    reused+=1
                else:
                    body=db.execute("INSERT INTO body(digest,imports,format) VALUES (?,?,'lean')",
                                    (key,encode(result['imports']))).lastrowid
                    for r in rs:
                        shape_hash=treehash(r['tree'])
                        terms,hashes=lex.loaded(r,shape_hash)
                        ident=put(db,body,(r['line'],r['kind'],r['name'],r['statement'],r.get('doc') or '',
                                          shape_hash,'loaded',r),terms=terms)
                        db.executemany("INSERT OR IGNORE INTO subtree VALUES (?,?)",
                                       ((h,ident) for h in hashes))
                path=pairs[module]['path'] if module in pairs else str(sources.get(module,'lean://'+module))
                db.execute("INSERT INTO file VALUES (?,?,?,?)",(sid,path,body,module))
            lex.trim()
            from .link_index import refresh
            refresh(db,sid)
            from .name_index import install
            install(db,sid)
        return dict(label=label,declarations=len(rows),modules=len(groups),revision=revision,
                    fingerprint=result['fingerprint'],index_reuse=lex.report(label,revision,reused,len(rows)))
