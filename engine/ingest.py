"""Worktrees, immutable Git trees, zip archives and loaded Lean environments."""
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from pathlib import Path
import os
import re
import subprocess
import time
import zipfile
from .store import digest,encode,snapshot,peak_mib
from .text import words,parse

def put(db,body,record):
    line,kind,name,sig,doc,fingerprint,status,extra=record
    ident=db.execute("""INSERT INTO decl(body,line,kind,name,short,statement,doc,shape,status,extra)
        VALUES(?,?,?,?,?,?,?,?,?,?)""",(body,line,kind,name,name.split('.')[-1],sig,doc,fingerprint,
                                       status,encode(extra))).lastrowid
    db.execute("INSERT INTO terms(rowid,label,signature,doc) VALUES (?,?,?,?)",
               (ident,words(name),words(sig),words(doc)))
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
            for path,data,marker in rows:
                key='source2:'+digest(data)
                b=db.execute("SELECT id FROM body WHERE digest=?",(key,)).fetchone()
                if not b:
                    imports,records=parse(data)
                    body=db.execute("INSERT INTO body(digest,imports,format) VALUES (?,?,'source')",
                                    (key,encode(imports))).lastrowid
                    for rec in records:put(db,body,rec)
                    new+=1
                else:body=b[0]
                db.execute("INSERT INTO manifest VALUES (?,?,?)",(path,body,marker))
                n+=1
                if n%128==0:db.commit()
            sid=snapshot(db,label,root,branch,rev,toolchain,origin)
            db.execute("DELETE FROM file WHERE snap=?",(sid,))
            db.execute("INSERT INTO file SELECT ?,* FROM manifest",(sid,))
            count=db.execute("""SELECT count(*) FROM (SELECT DISTINCT body FROM manifest) m
                      JOIN decl d ON d.body=m.body""").fetchone()[0]
            if before_commit is not None:
                before_commit(db,count)
        return dict(label=label,files=n,new_texts=new,declarations=count,rev=rev,
                    seconds=round(time.perf_counter()-start,3),peak_mib=peak_mib())

    def environment(self,result,label='lean',sources=None):
        """Accept only a trusted local worker response, never a user search result."""
        from .structural import subhashes,treehash
        db=self.db
        rows=result['rows']
        bad=[r['name'] for r in rows if r['status']!='loaded']
        if bad:raise ValueError(f"Unloaded declarations: {bad[:6]}")
        groups={}
        for r in rows:groups.setdefault(r['module'],[]).append(r)
        with db:
            version=result['toolchain']
            m=re.search(r'Lean \(version ([^,]+)',version)
            sid=snapshot(db,label,'Lean','',result['fingerprint'],m[1] if m else version,'environment',
                         {'imports':result['imports'],'compiler':version,'receipt':result.get('receipt')})
            db.execute("DELETE FROM file WHERE snap=?",(sid,))
            for module,rs in groups.items():
                key='lean:'+digest(encode([result['fingerprint'],rs]).encode())
                found=db.execute("SELECT id FROM body WHERE digest=?",(key,)).fetchone()
                if found:body=found[0]
                else:
                    body=db.execute("INSERT INTO body(digest,imports,format) VALUES (?,?,'lean')",
                                    (key,encode(result['imports']))).lastrowid
                    for r in rs:
                        ident=put(db,body,(r['line'],r['kind'],r['name'],r['statement'],r.get('doc') or '',
                                          treehash(r['tree']),'loaded',r))
                        db.executemany("INSERT OR IGNORE INTO subtree VALUES (?,?)",
                                       ((h,ident) for h in subhashes(r['tree'])))
                path=(sources or {}).get(module,'lean://'+module)
                db.execute("INSERT INTO file VALUES (?,?,?,?)",(sid,path,body,module))
            from .link_index import refresh
            refresh(db,sid)
        return dict(label=label,declarations=len(rows),modules=len(groups),fingerprint=result['fingerprint'])
