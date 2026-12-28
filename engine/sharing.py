"""Immutable local Lean publications. Drafts are files, reviewed bytes live in SQLite."""
from contextlib import contextmanager
import os
from pathlib import Path
import re
import secrets
import stat
import time

from . import ingest, name_index, text
from .store import digest

MAX_BYTES = 2 * 1024**2
NO_EXPIRY = 253402300799.0
_HEX = re.compile('[0-9a-f]{64}')
_DEVICE = re.compile(r'(?:CON|PRN|AUX|NUL|CONIN\$|CONOUT\$|(?:LPT|COM)[1-9¹²³])', re.I)
_README = """# Local Lean review workspace

Keep editable Lean files in drafts/ and local papers or notes in papers/.
Publish only material suitable for other catalogue users. Papers stay local.
The paper field is a citation. Run these commands from a directory using this database.

    python -m engine share publish PROJECT SOURCE --author ID --title TITLE [--paper CITATION] [--ref LEANREF] [--ttl-hours 168]
    python -m engine share find QUERY
    python -m engine share show ITEM
    python -m engine share assign ITEM --actor REVIEWER --task TASK
    python -m engine share checkout ITEM PROJECT NewDraft.lean
    python -m engine share audit ITEM --forbid sorryAx
    python -m engine share feedback ITEM bad_link --actor ID --message TEXT
    python -m engine share inbox ID

Replace the capitalized placeholders. Omit brackets around optional arguments.
SOURCE must be a regular UTF-8 .lean file up to 2 MiB under this workspace's
drafts directory or an exact source path in a current indexed project.
The catalogue stores a snapshot. Editing a draft does not change a share.
Publish a new item for each correction. Keep author attribution accurate.

Without a reference the declarations are source previews. For loaded evidence,
use a current leanref with a source and object pair pinned at extraction.
The operator attests that the object came from those bytes. Review this separately.
Loading is relative to pinned imports. Review dependencies and axioms before use.
Never execute another author's code without reading it first.
Never edit or compile into views, hardlinks or libraries. Use checkout for edits.
Keep all builds separate. These review commands never run Lean.
Only the owner should choose names or accept work after auditing it.
Back up your editable drafts and papers separately. See Sharing.md for details.
Shares stay under review unless withdrawn or accepted. An optional lifetime
of 1 to 720 hours applies only to unaccepted shares. Pruning removes expired
or withdrawn code and declaration listings, retaining publication metadata.
"""


def ensure(db):
    db.execute("""CREATE TABLE IF NOT EXISTS shared_item(
        id TEXT PRIMARY KEY, project TEXT NOT NULL, author TEXT NOT NULL, title TEXT NOT NULL,
        paper TEXT, module TEXT NOT NULL, source_sha256 TEXT NOT NULL, ref TEXT,
        created REAL NOT NULL, expires REAL NOT NULL, code BLOB, withdrawn REAL,
        evidence TEXT NOT NULL, label TEXT, revision TEXT, source_revision TEXT,
        receipt_sha256 TEXT, object_sha256 TEXT, basis TEXT, source_path TEXT, pruned REAL, accepted REAL)""")
    db.execute("""CREATE TABLE IF NOT EXISTS shared_decl(
        item TEXT NOT NULL, name TEXT NOT NULL, line INTEGER, statement TEXT, kind TEXT, decl INTEGER)""")
    db.execute("CREATE INDEX IF NOT EXISTS shared_byitem ON shared_decl(item,name)")
    db.execute("CREATE INDEX IF NOT EXISTS shared_byname ON shared_decl(name,item)")
    db.execute("CREATE INDEX IF NOT EXISTS shared_project ON shared_item(project,created)")


@contextmanager
def _write(db):
    if db.in_transaction:
        raise ValueError('Start a new transaction for a share action')
    with db:
        db.execute('BEGIN IMMEDIATE')
        ensure(db)
        yield


def _field(value, length, name):
    if (type(value) is not str or not value.strip() or value.strip()!=value or
            len(value)>length or not value.isprintable()):
        raise ValueError('Invalid '+name)


def _absolute(path):
    path = Path(path)
    if '..' in path.parts or (path.anchor and not path.is_absolute()):
        raise ValueError('No traversal or drive-relative paths')
    path = path.absolute()
    if path.anchor.startswith('\\\\') or any(
            x.casefold() in ('.git','.lake') or _DEVICE.fullmatch(x.partition('.')[0].rstrip())
            or x.endswith(('.', ' ')) or not x.isprintable() or any(c in x for c in '<>:"\\|?*')
            for x in path.parts[1:]):
        raise ValueError('Unsafe local path')
    return path


def _regular(path, directory=False):
    info = path.lstat()
    check = stat.S_ISDIR if directory else stat.S_ISREG
    if (not check(info.st_mode) or
            getattr(info,'st_file_attributes',0) & getattr(stat,"FILE_ATTRIBUTE_REPARSE_POINT",0x400)):
        raise ValueError('Unsafe path '+path.name)
    return info


def _directory(path):
    for parent in reversed(path.parents):
        _regular(parent,True)
    _regular(path,True)
    if path.resolve(strict=True)!=path:
        raise ValueError('Redirected directory')


def _paths(data,project,create=False):
    if not isinstance(project,str) or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]{0,79}',project):
        raise ValueError('Expected a simple local project ID')
    data = _absolute(data)
    root = _absolute(data/'collaboration'/project)
    _directory(data)
    paths = dict(root=root,drafts=root/'drafts',papers=root/'papers',readme=root/'README.md')
    for p in (root.parent,root,paths['drafts'],paths['papers']):
        if create:
            p.mkdir(exist_ok=True)
        _regular(p,True)
    return paths


def init(data,project):
    paths = _paths(data,project,True)
    try:
        with paths['readme'].open('x',encoding='utf8') as fp:
            fp.write(_README)
    except FileExistsError:
        if _regular(paths['readme']).st_nlink!=1:
            raise ValueError('Refusing a linked README')
    return dict(project=project, **{k:str(v) for k,v in paths.items()})


def _read(path,limit=MAX_BYTES,single=True):
    _directory(path.parent)
    before = _regular(path)
    if before.st_size>limit or (single and before.st_nlink!=1):
        raise ValueError('Oversized or linked input')
    with path.open('rb') as fp:
        if not os.path.samestat(before,os.fstat(fp.fileno())):
            raise ValueError('Input changed before opening')
        raw = fp.read(limit+1)
    after = _regular(path)
    if (len(raw)!=before.st_size or not os.path.samestat(before,after)
            or before.st_mtime_ns!=after.st_mtime_ns or before.st_nlink!=after.st_nlink):
        raise ValueError('Input changed during publication')
    return raw


def _worktree(db, path):
    """Only current indexed source paths can be previews outside drafts."""
    row = db.execute("""SELECT s.label,s.rev,b.digest FROM file f
            JOIN snapshot s ON s.id=f.snap JOIN body b ON b.id=f.body
            WHERE s.origin='worktree' AND f.path=? AND b.format='source'
            ORDER BY s.stamp DESC,s.id LIMIT 1""",(str(path),)).fetchone()
    if not row:
        raise ValueError('Expected a draft or a current indexed Lean source path')
    return tuple(row)


def _loaded(db, entry, path):
    """Require an active publication with a locally pinned source/object pair."""
    if not entry['active'] or path != _absolute(entry['path']):
        raise ValueError('Use a current leanref and its original source path')
    _directory(path.parent)
    info = _regular(path)
    if info.st_size>MAX_BYTES or info.st_nlink!=1:
        raise ValueError('Oversized or linked input')
    pin = ingest.source_binding(db, entry['label'], entry['revision'], entry['module'])
    if _absolute(pin['path'])!=path or pin['basis']!='operator_pinned_pair':
        raise ValueError('Source path or evidence mismatch')
    return dict(module=entry['module'],evidence='loaded',label=entry['label'],
                revision=entry['revision'],source_sha256=pin['source_sha256'],
                object_sha256=pin['object_sha256'],receipt_sha256=pin['receipt_sha256'],
                basis=pin['basis'])


def publish(db, *, data, project, source, author, title, paper='', ref='', ttl_hours=None):
    _field(author,128,'author')
    _field(title,512,'title')
    if paper!='':
        _field(paper,2048,'paper')
    if ttl_hours is not None and (type(ttl_hours)!=int or not 1<=ttl_hours<=720):
        raise ValueError('Lifetime must be 1 to 720 hours')
    drafts = _paths(data,project)['drafts']
    path = _absolute(source)
    if path.suffix!='.lean':
        raise ValueError('Expected a Lean source file')
    entry = name_index.resolve(db,ref) if ref!='' else None
    current = None
    attributes = dict(module=path.stem,evidence='preview',label=None,revision=None,
                      source_revision=None,receipt_sha256=None,object_sha256=None,basis=None)
    if entry:
        attributes.update(_loaded(db,entry,path))
    elif not path.is_relative_to(drafts):
        current = _worktree(db,path)
        attributes['source_revision'] = current[1]
    raw = _read(path)
    sha = digest(raw)
    raw.decode('utf-8-sig')
    if current and current[2]!='source2:'+sha:
        raise ValueError('Source changed since indexing')
    if entry:
        if attributes.pop('source_sha256')!=sha:
            raise ValueError('Source changed since extraction')
    else:
        _,records = text.parse(raw,fingerprint=False)
    item = secrets.token_hex(32)
    with _write(db):
        if current and _worktree(db,path)!=current:
            raise ValueError('Source publication changed')
        if entry and name_index.resolve(db,ref)!=entry:
            raise ValueError('Stale reference')
        now = time.time()
        fields = dict(id=item,project=project,author=author,title=title,paper=paper,
                      source_sha256=sha,source_path=str(path),ref=ref,created=now,
                      expires=now+ttl_hours*3600 if ttl_hours else NO_EXPIRY,
                      withdrawn=None,accepted=None,pruned=None,**attributes)
        db.execute("INSERT INTO shared_item("+','.join(fields)+",code) VALUES ("+
                   ','.join(':'+k for k in fields)+",:code)",dict(fields,code=raw))
        if entry:
            db.execute("""INSERT INTO shared_decl(item,name,line,statement,kind,decl)
                SELECT ?,d.name,d.line,d.statement,d.kind,d.id
                FROM snapshot s JOIN file f ON f.snap=s.id JOIN decl d ON d.body=f.body
                WHERE s.label=? AND s.rev=? AND s.origin='environment' AND f.marker=?
                      AND f.path=? AND d.status='loaded'""",
                (item,entry['label'],entry['revision'],entry['module'],entry['path']))
            if not db.execute("SELECT 1 FROM shared_decl WHERE item=? AND decl=?",
                              (item,entry['id'])).fetchone():
                raise ValueError('Missing selected declaration')
        else:
            db.executemany("INSERT INTO shared_decl(item,name,line,statement,kind) VALUES(?,?,?,?,?)",
                           ((item,r[2],r[0],r[3],r[1]) for r in records))
        count = db.execute("SELECT count(*) FROM shared_decl WHERE item=?",(item,)).fetchone()[0]
    return dict(fields,bytes=len(raw),declarations=count)


def _item(item):
    if not isinstance(item,str) or not _HEX.fullmatch(item):
        raise ValueError('Invalid item ID')


def withdraw(db,item,actor):
    _item(item)
    _field(actor,128,'actor')
    with _write(db):
        now = time.time()
        change = db.execute("""UPDATE shared_item SET withdrawn=?
            WHERE id=? AND author=? AND withdrawn IS NULL AND accepted IS NULL AND pruned IS NULL""",
            (now,item,actor))
        if change.rowcount!=1:
            raise ValueError('Only the author can withdraw an open item')
    return dict(id=item,withdrawn=now)


def prune(db):
    with _write(db):
        now = time.time()
        eligible = "accepted IS NULL AND pruned IS NULL AND (expires<=? OR withdrawn IS NOT NULL)"
        deleted = db.execute("DELETE FROM shared_decl WHERE item IN (SELECT id FROM shared_item WHERE "+
                             eligible+")",(now,)).rowcount
        removed = db.execute("UPDATE shared_item SET code=NULL,pruned=? WHERE "+eligible,(now,now)).rowcount
    return dict(pruned=removed,declarations=deleted)


def checkout(db,item,data,project,filename):
    _item(item)
    if not isinstance(filename,str) or not re.fullmatch(r"[^\W\d][\w']*\.lean",filename):
        raise ValueError('Expected a single Lean module filename')
    target = _absolute(_paths(data,project)['drafts']/filename)
    row = db.execute("""SELECT substr(code,1,?),source_sha256 FROM shared_item
        WHERE id=? AND withdrawn IS NULL AND pruned IS NULL AND (accepted IS NOT NULL OR expires>?)""",
        (MAX_BYTES+1,item,time.time())).fetchone()
    if not row or not isinstance(row[0],bytes) or len(row[0])>MAX_BYTES or digest(row[0])!=row[1]:
        raise ValueError('Item is unavailable or changed')
    _directory(target.parent)
    with target.open('xb') as fp:
        fp.write(row[0])
    return dict(item=item,project=project,path=str(target),source_sha256=row[1],bytes=len(row[0]))
