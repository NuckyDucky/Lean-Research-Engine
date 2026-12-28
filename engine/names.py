"""Read-only theorem appendix and explicit, local naming decisions.

Dates distinguish catalogue entries. They never establish authorship or priority.
"""
from datetime import datetime
import re

from . import name_index, name_log

REF = re.compile(r"leanref-[0-9a-f]{64}")
NOTE = ("Dates mark catalogue publication or draft recording. Compare statements, "
        "assumptions, groups and full dependency audits before choosing. "
        "Search coverage is incomplete. No name here proves novelty or strength.")


def _draft(event):
    stamp = datetime.fromisoformat(event["utc"].replace("Z", "+00:00"))
    return f"{event['name']}__{stamp:%Y%m%d_%H%M%S}_{event['hash'][:12]}"


def _installed(db):
    return bool(db.execute("SELECT 1 FROM sqlite_schema WHERE name='name_publication'").fetchone())


def _history(db, name, limit, offset):
    log = name_log.history(db, name, limit, offset)
    for event in log["entries"]:
        if event["action"] == "draft":
            event["draft_name"] = _draft(event)
            if _installed(db):
                entries = name_index.lookup(db, event["draft_name"], limit=1)
                event["active_candidates"] = entries["active_count"]
    selected = log["current"]
    if selected and selected["ref"]:
        log["target"] = name_index.resolve(db, selected["ref"])
    return log


def conflicts(db, limit, offset):
    """Group active loaded theorem spellings. A shared spelling is not a conflict verdict."""
    query = """SELECT d.name AS spelling,d.shape,s.id AS snap
        FROM snapshot s CROSS JOIN file f CROSS JOIN decl d INDEXED BY bybody
        WHERE s.origin='environment' AND f.snap=s.id AND d.body=f.body
        AND d.status='loaded' AND d.kind IN ('theorem','lemma')"""
    if db.execute("SELECT 1 FROM sqlite_schema WHERE name='name_summary'").fetchone():
        from .name_summary import ENTRIES
        # Fall back per body for older registrations or a partial migration.
        per_body = ENTRIES.replace("d.body=?", "d.body=f.body")
        query = f"""SELECT json_extract(j.value,'$[0]') AS spelling,
                   json_extract(j.value,'$[1]') AS shape,s.id AS snap
            FROM snapshot s CROSS JOIN file f CROSS JOIN body b
            LEFT JOIN name_summary n ON n.body=f.body AND n.digest=b.digest
            CROSS JOIN json_each(coalesce(n.entries,({per_body}))) j
            WHERE s.origin='environment' AND f.snap=s.id AND b.id=f.body"""
    rows = db.execute(f"""
        WITH groups AS (
            SELECT spelling AS name, count(*) AS entries, count(DISTINCT snap) AS profiles,
                   count(DISTINCT shape) AS type_shapes, count(*)-count(shape) AS unknown_shapes
            FROM ({query}) GROUP BY spelling HAVING count(*)>1)
        SELECT *,count(*) OVER () AS total FROM groups
        ORDER BY type_shapes DESC,entries DESC,name LIMIT ? OFFSET ?""", (limit, offset))
    items = [dict(r) for r in rows]
    return dict(scope="active loaded theorem names", total=items[0]["total"] if items else
                (None if offset else 0), items=[{k:v for k,v in item.items() if k!="total"}
                                                 for item in items],
                limit=limit, offset=offset, note=NOTE)


def reviews(db, limit, offset):
    heads = []
    if db.execute("SELECT 1 FROM sqlite_schema WHERE name='name_head'").fetchone():
        heads = db.execute("SELECT name FROM name_head ORDER BY name LIMIT ? OFFSET ?",
                           (limit, offset)).fetchall()
    return dict(scope="reviewed and proposed names", limit=limit, offset=offset,
                items=[_history(db, r[0], 1, 0) for r in heads], note=NOTE)


def appendix(db, ident, limit=10, offset=0, links=False, joint=None):
    result = _appendix(db,ident,limit,offset)
    if joint is not None:
        if not isinstance(joint,list) or not REF.fullmatch(ident):
            raise ValueError("Select a current leanref and additional references with joint")
        from .joint import preflight
        result["joint"] = preflight(db,[ident,*joint],limit=limit)
    if links:
        if ident in ("*","?"):
            raise ValueError("Use a full name or a reference for cross-project links")
        from .cross_links import explore
        item = result.get("item")
        result["links"] = explore(db,item["name"] if item else ident,limit,offset,item)
    return result


def _appendix(db, ident, limit, offset):
    if type(limit) is not int or type(offset) is not int or not 1 <= limit <= 100 or not 0 <= offset < 2**63:
        raise ValueError("Expected limit 1..100 and nonnegative offset")
    if not isinstance(ident, str) or not ident.strip() or len(ident)>2048:
        raise ValueError("Use the exact qualified name, a leanref, * for collisions or ? for reviews")
    if ident == "*":
        return conflicts(db, limit, offset)
    if ident == "?":
        return reviews(db, limit, offset)
    if REF.fullmatch(ident):
        return dict(item=name_index.resolve(db, ident), note=NOTE)
    if ident.startswith("dated:"):
        return dict(item=name_index.resolve_dated(db, ident[6:]), note=NOTE)
    if _installed(db):
        result = name_index.lookup(db, ident, limit=limit, offset=offset)
    else:
        result = dict(name=ident, total=None, active_count=None, items=[], limit=limit, offset=offset,
                      unavailable="No publication index yet. Check sources or backfill earlier publications.")
    result["review"] = _history(db, ident, limit, offset)
    result["ambiguous"] = result["active_count"] > 1 if result["active_count"] is not None else None
    if result["review"].get("target"):
        result["review"]["needs_reconfirmation"] = not result["review"]["target"]["active"]
    result["previews"] = [dict(row) for row in db.execute("""
        SELECT d.id,s.label,s.rev AS revision,d.line,d.kind,d.status,f.path
        FROM decl d CROSS JOIN file f CROSS JOIN snapshot s
        WHERE d.name=? AND d.body=f.body AND f.snap=s.id AND s.origin!='environment'
        ORDER BY s.stamp DESC,f.path,d.id LIMIT ? OFFSET ?""", (ident, limit, offset))]
    if db.execute("SELECT 1 FROM sqlite_schema WHERE name='shared_decl'").fetchone():
        import time
        result["shared"] = [dict(row) for row in db.execute("""
            SELECT DISTINCT i.id,i.project,i.author,i.title,i.evidence,i.accepted,i.ref,i.revision,i.created
            FROM shared_decl d JOIN shared_item i ON i.id=d.item
            WHERE d.name=? AND i.withdrawn IS NULL AND i.pruned IS NULL AND i.expires>?
            ORDER BY i.created DESC,i.id LIMIT ? OFFSET ?""",(ident,time.time(),limit,offset))]
    result["note"] = NOTE
    return result

def pin(db, value, label=None):
    """Only explicit occurrence or reviewed selectors can take this path."""
    if value.startswith("chosen:"):
        decision = name_log.verify(db, value[7:])["current"]
        if not decision or decision["action"] not in ("preferred", "alias"):
            raise ValueError("No current selection. Review the name in the appendix.")
        value = decision["ref"]
    item = (name_index.resolve_dated(db, value[6:]) if value.startswith("dated:")
            else name_index.resolve(db, value))
    if label is not None and item["label"] != label:
        raise ValueError("Selected name is bound to another snapshot")
    if not item["active"]:
        raise ValueError("Historical name selection. Review the current pin in the appendix.")
    return item["id"], item["label"]


def decide(db, *, name, action, ref="", actor, reason, expected):
    """Operator action only. Never expose a write through MCP."""
    if db.in_transaction:
        raise ValueError("A name decision requires a fresh transaction")
    if action in ("draft", "reopen") and ref:
        raise ValueError("Omit --ref for a draft or reopening")
    with db:
        db.execute("BEGIN IMMEDIATE")
        if action == "draft" and not re.fullmatch(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*",name):
            raise ValueError("Draft names use simple dotted Lean identifiers")
        if action not in ("draft", "reopen"):
            entry = name_index.resolve(db, ref)
            if action != "retired" and not entry["active"]:
                raise ValueError("Historical target. Review the current publication first.")
        report = name_log.record(db, name=name, ref=ref, action=action, actor=actor,
                                 reason=reason, expected=expected)
        if action == "draft":
            report["draft_name"] = _draft(report["entry"])
        report["source_changed"] = False
        return report
