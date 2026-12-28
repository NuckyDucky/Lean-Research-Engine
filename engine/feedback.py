"""Local feedback on temporary shared items. Actor labels are attributions.

No notification is sent. The inbox is a filtered view of the immutable log.
Event IDs order simultaneous votes and identify the issue a resolution closes.
"""
import re
import time
import unicodedata

from .name_log import _transaction


KINDS = ("up", "down", "clear", "comment", "bad_link", "correction", "resolved")
_ID = re.compile("[0-9a-f]{64}")
_VOTES = "kind IN ('up','down','clear')"
_INBOX = "kind IN ('comment','bad_link','correction')"
_ACTIVE = "i.withdrawn IS NULL AND i.expires>?"
_SCHEMA = (
    """CREATE TABLE shared_feedback(
       id INTEGER PRIMARY KEY CHECK(id>0), item TEXT NOT NULL, author TEXT NOT NULL,
       actor TEXT NOT NULL, voter TEXT NOT NULL, kind TEXT NOT NULL,
       message TEXT NOT NULL, target TEXT NOT NULL, replacement TEXT NOT NULL,
       created REAL NOT NULL)""",
    "CREATE INDEX feedback_thread ON shared_feedback(item,id DESC,kind)",
    f"CREATE INDEX feedback_inbox ON shared_feedback(author,id DESC,item) WHERE {_INBOX}",
    f"CREATE INDEX feedback_votes ON shared_feedback(item,voter,id DESC) WHERE {_VOTES}",
    "CREATE UNIQUE INDEX feedback_resolution ON shared_feedback(target) WHERE kind='resolved'",
    """CREATE TRIGGER feedback_no_update BEFORE UPDATE ON shared_feedback
       BEGIN SELECT RAISE(ABORT,'shared_feedback is append-only'); END""",
    """CREATE TRIGGER feedback_no_delete BEFORE DELETE ON shared_feedback
       BEGIN SELECT RAISE(ABORT,'shared_feedback is append-only'); END""",
    # REPLACE may bypass DELETE triggers on both primary and unique keys.
    """CREATE TRIGGER feedback_no_replace BEFORE INSERT ON shared_feedback
       WHEN EXISTS (SELECT 1 FROM shared_feedback WHERE id=NEW.id)
         OR (NEW.kind='resolved' AND EXISTS (
           SELECT 1 FROM shared_feedback WHERE kind='resolved' AND target=NEW.target))
       BEGIN SELECT RAISE(ABORT,'shared_feedback is append-only'); END""",
)


def _present(db, table):
    return db.execute("SELECT 1 FROM main.sqlite_schema WHERE type='table' AND name=?",
                      (table,)).fetchone() is not None


def _item(value):
    if type(value) is not str or not _ID.fullmatch(value):
        raise ValueError("Expected a shared item ID of 64 lowercase hex digits")


def _actor(value):
    if (type(value) is not str or not 1 <= len(value) <= 256 or not value.isprintable()
            or value.strip() != value):
        raise ValueError("Expected a nonblank actor without surrounding whitespace")
    return unicodedata.normalize("NFKC", value).casefold()


def _validate(item, actor, kind, message, target, replacement):
    _item(item)
    _actor(actor)
    if type(kind) is not str or kind not in KINDS:
        raise ValueError("Unknown feedback kind")
    if (type(message) is not str or len(message) > 8192 or
            any(not c.isprintable() and c not in "\t\n\r" for c in message)):
        raise ValueError("Invalid feedback message")
    if kind in ("comment", "correction") and not message.strip():
        raise ValueError("A comment or correction requires a message")
    if kind == "resolved" and type(target) is int:
        target = str(target)
    if type(target) is not str or len(target) > 2048 or not target.isprintable():
        raise ValueError("Invalid feedback target")
    if kind == "resolved" and (not re.fullmatch("[1-9][0-9]{0,18}", target) or int(target) >= 2**63):
        raise ValueError("Expected an issue event ID to resolve")
    if replacement != "":
        _item(replacement)
        if replacement == item:
            raise ValueError("Replacement must be a different shared item")
    if kind in ("up", "down", "clear") and (message or target or replacement):
        raise ValueError("Use a separate comment or issue for vote details")
    return target


def _active(db, item, now):
    return db.execute(f"SELECT i.author FROM main.shared_item i WHERE i.id=? AND {_ACTIVE}",
                      (item, now)).fetchone()


def _summary(db, item, now):
    up = down = comments = issues = closed = events = 0
    if _present(db, "shared_feedback") and _active(db, item, now):
        up, down = db.execute(f"""
            SELECT count(*) FILTER (WHERE kind='up'),count(*) FILTER (WHERE kind='down')
            FROM main.shared_feedback WHERE id IN (
                SELECT max(id) FROM main.shared_feedback WHERE item=? AND {_VOTES} GROUP BY voter
            )""", (item,)).fetchone()
        events, comments, issues, closed = db.execute("""
            SELECT count(*), count(*) FILTER (WHERE kind='comment'),
                   count(*) FILTER (WHERE kind IN ('bad_link','correction')),
                   count(*) FILTER (WHERE kind='resolved')
            FROM main.shared_feedback WHERE item=?""", (item,)).fetchone()
    return dict(item=item, up=up, down=down, score=up-down, events=events, comments=comments,
                issues=issues, open_issues=issues-closed)


def summary(db, item):
    """One current vote per voter. Clearing a vote leaves its history intact."""
    _item(item)
    with _transaction(db):
        return _summary(db, item, time.time())


def record(db, *, item, actor, kind, message="", target="", replacement=""):
    """Append under the same transaction as the lifetime and ownership checks."""
    target = _validate(item, actor, kind, message, target, replacement)
    with _transaction(db, write=True):
        now = time.time()
        row = _present(db, "shared_item") and _active(db, item, now)
        if not row:
            raise ValueError("Expected an active shared item")
        author, = row
        voter = _actor(actor)
        if kind in ("up", "down", "clear") and voter == _actor(author):
            raise ValueError("Authors cannot vote on their own items")
        if replacement and not _active(db, replacement, now):
            raise ValueError("Expected an active replacement item")
        if not _present(db, "shared_feedback"):
            for statement in _SCHEMA:
                db.execute(statement)
        if kind == "resolved":
            if actor != author:
                raise ValueError("Only the item's author may resolve an issue")
            issue = db.execute("""SELECT 1 FROM main.shared_feedback
                WHERE id=? AND item=? AND author=? AND kind IN ('bad_link','correction')
                AND NOT EXISTS (SELECT 1 FROM main.shared_feedback WHERE kind='resolved' AND target=?)""",
                               (int(target), item, author, target)).fetchone()
            if not issue:
                raise ValueError("Expected an open issue on this item")
        entry = dict(item=item, author=author, actor=actor, kind=kind, message=message,
                     target=target, replacement=replacement, created=now)
        inserted = db.execute("""INSERT INTO main.shared_feedback
            (item,author,actor,kind,message,target,replacement,created,voter)
            VALUES(:item,:author,:actor,:kind,:message,:target,:replacement,:created,:voter)""",
                              dict(entry, voter=voter))
        if inserted.rowcount != 1:
            raise ValueError("Feedback was not recorded")
        entry["id"] = inserted.lastrowid
        return dict(entry=entry, summary=_summary(db, item, now))


def _page(db, limit, offset, *, item=None, actor=None):
    if type(limit) is not int or not 1 <= limit <= 100 or type(offset) is not int or not 0 <= offset < 2**63:
        raise ValueError("Expected limit 1..100 and nonnegative offset")
    result = dict(entries=[], count=0, limit=limit, offset=offset)
    if item is None:
        result["actor"] = actor
        condition, key = f"f.author=? AND f.{_INBOX}", actor
    else:
        result["item"] = item
        condition, key = "f.item=?", item
    with _transaction(db):
        if not _present(db, "shared_feedback"):
            return result
        now = time.time()
        source = f""" FROM main.shared_feedback f JOIN main.shared_item i
            ON i.id=f.item AND i.author=f.author WHERE {condition} AND {_ACTIVE}"""
        result["count"], = db.execute("SELECT count(*)" + source, (key, now)).fetchone()
        rows = db.execute("""SELECT f.id,f.item,f.author,f.actor,f.kind,f.message,f.target,
            f.replacement,f.created,i.project,i.expires,
            (SELECT r.id FROM main.shared_feedback r
                WHERE r.kind='resolved' AND r.target=CAST(f.id AS TEXT)) AS resolved_by,
            EXISTS(SELECT 1 FROM main.shared_item p
                WHERE p.id=f.replacement AND p.withdrawn IS NULL AND p.expires>?) AS replacement_active"""
            + source + " ORDER BY f.id DESC LIMIT ? OFFSET ?", (now, key, now, limit, offset))
        fields = [col[0] for col in rows.description]
        result["entries"] = [dict(zip(fields, row), replacement_active=bool(row[-1])) for row in rows]
    return result


def thread(db, item, limit=20, offset=0):
    """All feedback on one active item, newest first."""
    _item(item)
    return _page(db, limit, offset, item=item)


def inbox(db, actor, limit=20, offset=0):
    """Comments and issues addressed to this author, including resolved issues."""
    _actor(actor)
    return _page(db, limit, offset, actor=actor)
