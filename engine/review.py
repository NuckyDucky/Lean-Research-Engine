"""Review state is independent of compiler and graph evidence."""
import os
import time

from . import feedback, name_index, name_log, sharing
from .store import digest, encode


def installed(db, table="shared_item"):
    return bool(db.execute("SELECT 1 FROM sqlite_schema WHERE type='table' AND name=?", (table,)).fetchone())


def active(db, item):
    sharing._item(item)
    if installed(db):
        row = db.execute("""SELECT * FROM shared_item WHERE id=? AND expires>? AND withdrawn IS NULL
                        AND pruned IS NULL AND length(code)<=?""",
                         (item, time.time(), sharing.MAX_BYTES)).fetchone()
        if row and isinstance(row["code"],bytes) and digest(row["code"]) == row["source_sha256"]:
            return dict(row)
    raise ValueError("Expected a shared item with intact source bytes")


def assignments(db, actor, limit=20, offset=0):
    if not installed(db, "shared_assignment"):
        return []
    rows = db.execute("""SELECT a.id,a.item,a.actor,a.task,a.created,i.title,i.project,i.accepted
        FROM shared_assignment a JOIN shared_item i ON i.id=a.item
        WHERE a.actor=? AND i.withdrawn IS NULL AND i.expires>?
        ORDER BY a.created DESC,a.id DESC LIMIT ? OFFSET ?""", (actor,time.time(),limit,offset))
    return [dict(row) for row in rows]


def assign(db, item, actor, task):
    feedback._actor(actor)
    sharing._field(task,1000,'review task')
    with name_log._transaction(db,write=True):
        active(db, item)
        db.execute("""CREATE TABLE IF NOT EXISTS shared_assignment(
            id INTEGER PRIMARY KEY,item TEXT,actor TEXT,task TEXT,created REAL,UNIQUE(item,actor,task))""")
        db.execute("INSERT OR IGNORE INTO shared_assignment(item,actor,task,created) VALUES(?,?,?,?)",
                   (item, actor, task, time.time()))
        return dict(db.execute("SELECT * FROM shared_assignment WHERE item=? AND actor=? AND task=?",
                               (item,actor,task)).fetchone())


def _view(data, entry, create):
    sharing._item(entry["id"])
    root = sharing._paths(data,entry["project"],create=create)["root"]
    view = root / "views" / entry["id"]
    for folder in (view.parent,view):
        if create:
            folder.mkdir(exist_ok=True)
        sharing._regular(folder,True)
    sharing._directory(view)
    # Never interpolate the module name or the original path into a view.
    return view/"snapshot",view/"source.lean"


def _verify(entry, snapshot, source):
    """Exactly two names for a completed view, one for an interrupted write."""
    origin = sharing._regular(snapshot)
    try:
        other = sharing._regular(source)
    except FileNotFoundError:
        other = None
    if origin.st_nlink != (2 if other else 1) or (other and not os.path.samestat(origin,other)):
        raise ValueError("Unrecognized links in review view")
    if digest(sharing._read(snapshot,single=False)) != entry["source_sha256"]:
        raise ValueError("Changed private snapshot")
    return other is not None


def links(db, data, item):
    """Only link a private snapshot of the database payload. Never the draft."""
    entry = active(db,item)
    snapshot, source = _view(data,entry,True)
    try:
        # A new POSIX snapshot is read-only from creation. NTFS link deletion
        # needs a writable attribute, so use the default permissions there.
        mode = 0o600 if os.name=="nt" else 0o400
        with open(snapshot,"xb",opener=lambda path,flags: os.open(path,flags,mode)) as stream:
            stream.write(entry["code"])
    except FileExistsError:
        pass
    if not _verify(entry,snapshot,source):
        try:
            os.link(snapshot,source)
        except FileExistsError:
            pass
        if not _verify(entry,snapshot,source):
            raise ValueError("Missing review link")
    active(db,item)
    return dict(item=item,view=str(snapshot.parent),source=str(source),
                source_sha256=entry["source_sha256"],hardlinks=1,module=entry["module"],
                revision=entry["revision"],evidence=entry["evidence"],immutable=True,
                note="Read only. Use checkout for a new editable file. Never compile into this view.")


def prune(db, data):
    """Prune payloads first. Preserve surprising disk contents for inspection."""
    result = sharing.prune(db)
    released = 0
    retained = []
    for entry in db.execute("SELECT * FROM shared_item WHERE pruned IS NOT NULL AND accepted IS NULL"):
        try:
            try:
                snapshot, source = _view(data,entry,False)
            except FileNotFoundError:
                continue
            if _verify(entry,snapshot,source):
                source.unlink()
                released += 1
            if _verify(entry,snapshot,source):
                raise ValueError("Unexpected new hardlink")
            snapshot.unlink()
            snapshot.parent.rmdir()
        except (ValueError,KeyError,OSError):
            retained.append(entry["id"])
    return dict(result,released_links=released,inspect_manually=retained)


def _current(db, row):
    if row["evidence"]!="loaded" or not row["ref"]:
        raise ValueError("Publish a loaded theorem with --ref before review")
    pin = name_index.resolve(db, row["ref"])
    if not pin["active"] or pin["kind"] not in ("theorem","lemma"):
        raise ValueError("Select a current loaded theorem")
    path = sharing._absolute(row["source_path"])
    evidence = sharing._loaded(db,pin,path)
    if any(row[k]!=value for k,value in evidence.items()):
        raise ValueError("Changed shared source or binding")
    if not db.execute("SELECT 1 FROM shared_decl WHERE item=? AND decl=? AND name=? AND kind=?",
                      (row["id"],pin["id"],pin["name"],pin["kind"])).fetchone():
        raise ValueError("Mismatched shared declaration")
    return pin


def audit_item(engine,data,item,forbid=None,require=None):
    """Check one exact theorem against the same loaded snapshot as the pin."""
    from .audit import _Indexed
    from .convenience import _Pinned
    db = engine.db
    row = active(db,item)
    pin = _current(db,row)
    ident = _Pinned(pin["id"],pin["label"])
    root = engine.get(ident)
    graph = _Indexed(db,root)
    # The normal audit starts with the supplied root, bypassing name lookup.
    # Reject a duplicate root or a separate graph scope before traversal.
    if (root["extra"].get("graph") or graph.group!=pin["group"]
            or graph.owner(pin["name"])!=pin["module"] or root["path"]!=pin["path"]):
        raise ValueError("Expected one unambiguous root in the loaded environment")
    checked = engine.audit(ident,scope="full",forbid=forbid,require=require,details=True)
    edges = checked.pop("edges")
    reached = checked.pop("reachable")
    checked["graph_sha256"] = digest(encode(["indexed-v1",pin["ref"],pin["statement_sha256"],
        sorted((k,sorted(v)) for k,v in edges.items()),checked["graph_axioms"]]).encode())
    ok = (checked.get("graph_complete") is True and checked.get("missing_count")==0
        and checked.get("truncated") is False and checked.get("status")=="loaded"
        and checked.get("graph_source")=="indexed" and set(edges)=={pin["name"],*reached}
        and all(checked.get(k)==pin[k] for k in ("id","name","revision","label"))
        and checked.get("graph_axiom_policy")==checked.get("axiom_policy")=="pass"
        and set(checked["axioms"])==set(checked["graph_axioms"])
        and "possible proof hole" not in checked["flags"] and not root["extra"].get("preview_cut")
        and (not forbid or checked.get("forbidden_status")=="absent_in_graph")
        and (not require or checked.get("required_status")=="found"))
    return dict(item=item,ref=pin["ref"],source_sha256=row["source_sha256"],basis=row["basis"],
                object_sha256=row["object_sha256"],receipt_sha256=row["receipt_sha256"],
                eligible=bool(ok),audit=checked,require=require or [],forbid=forbid or [],
                note="Indexed dependencies for this theorem only. The operator attests the source/object pair. Review premises and compilation separately.")


def accept(engine, data, item, name, actor, reason, expected, forbid=None, require=None):
    """Audit a consistent read snapshot, then compare its bindings under a short write lock."""
    from .sharing import NO_EXPIRY
    db = engine.db
    if db.in_transaction:
        raise ValueError("Use a fresh connection for acceptance")
    with name_log._transaction(db):
        stamp = db.execute("PRAGMA data_version").fetchone()[0]
        original = active(db, item)
        if original["accepted"] is not None:
            raise ValueError("Already accepted")
        report = audit_item(engine, data, item, forbid, require)
        if not report["eligible"]:
            raise ValueError("Acceptance requires a complete matching audit. Inspect share audit first.")
        graph = report["audit"]
        version = encode(report)
    with name_log._transaction(db, write=True):
        entry = active(db, item)
        if entry!=original or db.execute("PRAGMA data_version").fetchone()[0]!=stamp:
            raise ValueError("Catalogue changed during review. Repeat the audit.")
        pin = _current(db,entry)
        if feedback.summary(db,item)["open_issues"]:
            raise ValueError("Resolve outstanding corrections and bad links first")
        event = name_log.record(db, name=name, ref=pin["ref"], action="preferred",
                                actor=actor, reason=reason, expected=expected)
        now = time.time()
        db.execute("""CREATE TABLE IF NOT EXISTS shared_acceptance(
            item TEXT PRIMARY KEY, name TEXT NOT NULL, event TEXT UNIQUE NOT NULL, report TEXT NOT NULL)""")
        db.execute("INSERT INTO shared_acceptance VALUES (?,?,?,?)", (item,name,event["head"],version))
        if db.execute("""UPDATE shared_item SET accepted=?,expires=? WHERE id=? AND accepted IS NULL
                       AND withdrawn IS NULL AND expires>?""", (now,NO_EXPIRY,item,now)).rowcount != 1:
            raise ValueError("Item closed during review")
        return dict(item=item, name=name, accepted=now, head=event["head"], ref=pin["ref"],
                    graph_sha256=graph["graph_sha256"], revision=graph["revision"],
                    source_changed=False, selector="chosen:"+name)
