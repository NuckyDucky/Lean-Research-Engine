"""Durable content store. Only manifests make items visible."""
import hashlib
import json
import sqlite3
import time
from pathlib import Path

SCHEMA = """
CREATE TABLE IF NOT EXISTS snapshot(
 id INTEGER PRIMARY KEY, label TEXT UNIQUE NOT NULL, root TEXT, branch TEXT, rev TEXT,
 toolchain TEXT, origin TEXT, stamp REAL, meta TEXT);
CREATE TABLE IF NOT EXISTS body(id INTEGER PRIMARY KEY, digest TEXT UNIQUE, imports TEXT, format TEXT);
CREATE TABLE IF NOT EXISTS file(
 snap INTEGER, path TEXT, body INTEGER, marker TEXT, PRIMARY KEY(snap,path)) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS filebody ON file(body,snap);
CREATE TABLE IF NOT EXISTS decl(
 id INTEGER PRIMARY KEY, body INTEGER NOT NULL, line INTEGER, kind TEXT, name TEXT,
 short TEXT, statement TEXT, doc TEXT, shape TEXT, status TEXT DEFAULT 'source', extra TEXT);
CREATE INDEX IF NOT EXISTS byname ON decl(name);
CREATE INDEX IF NOT EXISTS byshort ON decl(short) WHERE name<>short;
CREATE INDEX IF NOT EXISTS bybody ON decl(body);
CREATE INDEX IF NOT EXISTS byshape ON decl(shape) WHERE shape IS NOT NULL;
CREATE VIRTUAL TABLE IF NOT EXISTS terms USING fts5(
 label,signature,doc,content='',detail=column,tokenize='unicode61 remove_diacritics 0');
CREATE VIRTUAL TABLE IF NOT EXISTS vocab USING fts5vocab(terms,'row');
CREATE TABLE IF NOT EXISTS state(key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS edges(
 scope TEXT, name TEXT, module TEXT, kind TEXT, deps TEXT, PRIMARY KEY(scope,name)) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS subtree(hash TEXT, decl INTEGER, PRIMARY KEY(hash,decl)) WITHOUT ROWID;
PRAGMA user_version=1;
"""

def digest(data):
    return hashlib.sha256(data).hexdigest()

def encode(data):
    return json.dumps(data, ensure_ascii=False, separators=(',',':'))

def connect(path, readonly=False):
    if str(path) != ':memory:':
        p = Path(path).resolve()
        if not readonly:
            p.parent.mkdir(parents=True,exist_ok=True)
        path = p.as_uri() + ('?mode=ro' if readonly else '?mode=rwc')
    db = sqlite3.connect(path, uri=True, timeout=45)
    db.row_factory = sqlite3.Row
    db.execute('PRAGMA cache_size=-65536')
    if db.execute("PRAGMA user_version").fetchone()[0] not in (0,1):
        raise ValueError("Unsupported database version")
    if not readonly:
        db.execute('PRAGMA journal_mode=WAL')
        db.execute('PRAGMA synchronous=NORMAL')
        db.executescript(SCHEMA)
    if str(path) != ':memory:' and p.name == 'research.db' and (p.parent / 'backup-control/settings.json').is_file():
        from .autobackup import wake
        try:
            wake(p.parent)
        except OSError:
            pass  # An unavailable monitor must not block catalogue access.
    return db

def snapshot(db,label,root,branch='',rev='',toolchain='',origin='source',meta=None):
    db.execute("""INSERT INTO snapshot(label,root,branch,rev,toolchain,origin,stamp,meta)
      VALUES (?,?,?,?,?,?,?,?) ON CONFLICT(label) DO UPDATE SET root=excluded.root,
      branch=excluded.branch,rev=excluded.rev,toolchain=excluded.toolchain,
      origin=excluded.origin,stamp=excluded.stamp,meta=excluded.meta""",
      (label,str(root),branch,rev,toolchain,origin,time.time(),encode(meta or {})))
    return db.execute("SELECT id FROM snapshot WHERE label=?",(label,)).fetchone()[0]

def checkpoint(db,key,value=None):
    if value is None:
        row=db.execute("SELECT value FROM state WHERE key=?",(key,)).fetchone()
        return json.loads(row[0]) if row else {}
    db.execute("INSERT OR REPLACE INTO state VALUES (?,?)",(key,encode(value)))

def peak_mib():
    import sys
    if sys.platform=='win32':
        import ctypes as c
        from ctypes import wintypes as w
        class Counters(c.Structure):
            _fields_=[("cb",w.DWORD),("faults",w.DWORD)]+[(f"size{i}",c.c_size_t) for i in range(8)]
        x=Counters()
        x.cb=c.sizeof(x)
        get=c.windll.kernel32.GetCurrentProcess
        get.restype=w.HANDLE
        if c.windll.psapi.GetProcessMemoryInfo(w.HANDLE(get()),c.byref(x),x.cb):
            return round(x.size0/1048576,2)
    else:
        import resource
        return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss /
                     (1048576 if sys.platform=='darwin' else 1024),2)
