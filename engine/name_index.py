"""Local names of published Lean declarations, including retired revisions.

Publication-to-body links and compact name lists reuse the original declarations.
The existing byname index serves every revision. A reference locates evidence,
it never authorizes a Lean import or turns an old result into a current one.
"""
import argparse
from contextlib import closing
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import sqlite3

from .store import checkpoint, digest, encode


def _ensure(db):
    if not db.in_transaction:
        raise ValueError('Name indexing requires a publication transaction')
    db.execute("""CREATE TABLE IF NOT EXISTS name_publication(
        id INTEGER PRIMARY KEY, label TEXT NOT NULL, revision TEXT NOT NULL,
        toolchain TEXT, stamp REAL, layout TEXT NOT NULL, UNIQUE(label,revision))""")
    db.execute("""CREATE TABLE IF NOT EXISTS name_file(
        pub INTEGER NOT NULL, module TEXT NOT NULL, body INTEGER NOT NULL,
        grp TEXT, path TEXT NOT NULL, PRIMARY KEY(pub,module)) WITHOUT ROWID""")
    db.execute("CREATE INDEX IF NOT EXISTS name_bybody ON name_file(body)")


def _record(db,label,revision,toolchain,stamp,files,groups):
    membership = {m:g for g, members in groups.items() for m in members}
    if groups and (len(membership) != sum(map(len, groups.values())) or
                   membership.keys() != {m for m, _, _ in files}):
        raise ValueError('Invalid name index import partition')
    rows = sorted((m, body, membership.get(m), path) for m, body, path in files)
    layout = digest(encode([toolchain, rows]).encode())
    old = db.execute("""SELECT layout,stamp FROM name_publication
                        WHERE label=? AND revision=?""", (label, revision)).fetchone()
    if old:
        if old[0] != layout:
            raise ValueError('Conflicting name index layout for this published revision')
        if old[1] is None and stamp is not None:
            db.execute("UPDATE name_publication SET stamp=? WHERE label=? AND revision=?",
                       (stamp, label, revision))
        return 0
    pub = db.execute("""INSERT INTO name_publication(label,revision,toolchain,stamp,layout)
                        VALUES(?,?,?,?,?)""", (label, revision, toolchain, stamp, layout)).lastrowid
    db.executemany("INSERT INTO name_file VALUES(?,?,?,?,?)", ((pub, *row) for row in rows))
    return len(rows)


def install(db,sid,*,summary=True):
    """Record the incoming environment in the same transaction as its file swap."""
    _ensure(db)
    row = db.execute("""SELECT label,rev,toolchain,stamp,meta FROM snapshot
                        WHERE id=? AND origin='environment'""", (sid,)).fetchone()
    if not row:
        raise ValueError('Expected a published environment')
    label, rev, chain, stamp, metadata = row
    groups = (json.loads(metadata or '{}').get('pins') or {}).get('import_groups') or {}
    files = list(db.execute("SELECT marker,body,path FROM file WHERE snap=?", (sid,)))
    from .name_summary import install as summarize
    if summary:
        summarize(db, sid)
    return _record(db,label,rev,chain,stamp,files,groups)


def backfill(db):
    """Index visible environments only. Staged runs cannot establish publication."""
    _ensure(db)
    active = list(db.execute("SELECT id FROM snapshot WHERE origin='environment'"))
    added = sum(install(db, sid) for sid, in active)
    return dict(active=len(active), files_added=added, publications=db.execute(
        'SELECT count(*) FROM name_publication').fetchone()[0])


_JOIN = """ CROSS JOIN name_file f INDEXED BY name_bybody
            CROSS JOIN name_publication p
            LEFT JOIN snapshot s ON s.label=p.label AND s.rev=p.revision AND s.origin='environment'
            LEFT JOIN file af ON af.snap=s.id AND af.path=f.path
                AND af.body=f.body AND af.marker=f.module
            WHERE d.status='loaded' AND f.body=d.body AND p.id=f.pub AND """
_BY_NAME = ' FROM decl d INDEXED BY byname'+_JOIN+'d.name=?'
_BY_ID = ' FROM decl d'+_JOIN+'d.id=?'
_FIELDS = """SELECT d.id,d.name,d.kind,d.line,d.status,d.shape AS type_shape,
             f.module,f.grp AS "group",f.path,p.label,p.revision,p.toolchain,p.stamp,
             af.snap IS NOT NULL AS active"""
_ORDER = ' ORDER BY active DESC,p.stamp DESC,p.label,p.revision,f.module,d.id'


def _ref(row):
    # The ID suffix is a local indexed locator. Always verify the identity
    # prefix, since the same declaration can be published under many pins.
    fields = [row[k] for k in ('label','revision','module','group','id','name','toolchain')]
    h = digest(encode(['leanref-v1', *fields]).encode())
    return f"leanref-{h[:48]}{row['id']:016x}"


def _item(db,row,full=False):
    item = dict(row)
    ref = _ref(item)
    date = ('undated' if item['stamp'] is None else
            datetime.fromtimestamp(item['stamp'],timezone.utc).strftime('%Y%m%d'))
    # Fetch the selected page only. Never materialize proof trees or import
    # revision-specific computed axiom data from a different publication.
    statement, count, axioms, source = db.execute("""
        SELECT statement,CASE WHEN json_type(extra,'$.dependencies')='array'
               THEN json_array_length(extra,'$.dependencies') END,json_extract(extra,'$.axioms'),
               json_extract(extra,'$.axiom_source') FROM decl WHERE id=?""", (item['id'],)).fetchone()
    item.update(active=bool(item['active']), origin='environment', ref=ref,
                dated_name=f"{item['name']}__{date}_{ref[8:20]}",
                statement_sha256=digest(statement.encode()), statement_preview=statement[:300],
                dependency_count=count,
                axioms=json.loads(axioms) if axioms is not None else None,
                axiom_source=source or ('export' if axioms is not None else None))
    if full:
        deps, types = db.execute("""SELECT json_extract(extra,'$.dependencies'),
                                    json_extract(extra,'$.type_dependencies')
                                    FROM decl WHERE id=?""",(item['id'],)).fetchone()
        item.update(dependencies=json.loads(deps) if deps is not None else None,
                    type_dependencies=json.loads(types) if types is not None else None)
    return item


def _reader(db):
    if not db.execute("SELECT 1 FROM sqlite_schema WHERE type='table' AND name='name_publication'").fetchone():
        raise ValueError('Name history is not installed. Run the name_index backfill first.')
    cur = db.cursor()
    cur.row_factory = sqlite3.Row
    return cur


def lookup(db,name,limit=20,offset=0):
    """Search only exact full names. Active profiles appear first."""
    if not isinstance(name,str) or not name:
        raise ValueError('Expected an exact declaration name')
    if type(limit)!=int or not 1<=limit<=100 or type(offset)!=int or not 0<=offset<2**63:
        raise ValueError('Expected a limit of 1–100 and nonnegative offset')
    cur = _reader(db)
    own = not db.in_transaction
    if own:
        db.execute('BEGIN')
    try:
        total, active = cur.execute('SELECT count(*),count(af.snap)'+_BY_NAME,(name,)).fetchone()
        rows = cur.execute(_FIELDS+_BY_NAME+_ORDER+' LIMIT ? OFFSET ?', (name,limit,offset))
        return dict(name=name,total=total,active_count=active,items=[_item(db,r) for r in rows],
                    limit=limit,offset=offset)
    finally:
        if own:
            db.rollback()


def _resolve(db,ref,full):
    if not isinstance(ref,str) or not re.fullmatch('leanref-[0-9a-f]{64}',ref):
        raise ValueError('Invalid Lean declaration reference')
    ident = int(ref[-16:],16)
    if 0<ident<2**63:
        for row in _reader(db).execute(_FIELDS+_BY_ID,(ident,)):
            if _ref(row)==ref:
                return _item(db,row,full)
    raise ValueError('Unknown Lean declaration reference')


def resolve_dated(db, spelling):
    """Require an unambiguous short alias, including the publication date."""
    match = re.fullmatch(r"(.+)__(undated|[0-9]{8})_([0-9a-f]{12})", spelling)
    if not match:
        raise ValueError("Expected a dated_name from the appendix")
    name, _, prefix = match.groups()
    found = None
    for row in _reader(db).execute(_FIELDS+_BY_NAME,(name,)):
        if _ref(row)[8:20] == prefix:
            item = _item(db, row)
            if item["dated_name"] == spelling:
                if found:
                    raise ValueError("Ambiguous dated name. Use the full leanref.")
                found = item
    if not found:
        raise ValueError("Unknown dated name. Check the appendix.")
    return found


def resolve(db,ref):
    return _resolve(db,ref,False)


def details(db,ref):
    return _resolve(db,ref,True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--db',required=True,type=Path)
    parser.add_argument('--apply',required=True,action='store_true')
    args = parser.parse_args()
    # No monitor, database creation, cache downloads or Lean workers.
    path = args.db.resolve(strict=True)
    with closing(sqlite3.connect(path.as_uri()+'?mode=rw',uri=True,timeout=10)) as db, db:
        if db.execute('PRAGMA user_version').fetchone()[0]!=1:
            raise ValueError('Expected an existing research database')
        db.execute('BEGIN IMMEDIATE')
        report = backfill(db)
    print(encode(report))


if __name__ == '__main__':
    main()
