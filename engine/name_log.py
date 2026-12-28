"""Explicit naming decisions, isolated from Lean sources and declaration rows.

Each human name has a compare-and-swap head. The chain detects accidental
edits and truncation against that head. An actor is an attribution, not a
signature. Keep a prior head or backup outside the database to detect rollback.
"""
from contextlib import contextmanager
from datetime import datetime, timezone
import re

from .store import digest, encode


ACTIONS = ("draft", "propose", "preferred", "alias", "retired", "reopen")
_NONDECISIONS = ("draft", "propose")
_PART = r"(?:[^\W\d][\w']*|«[^«»]+»)"
_NAME = re.compile(_PART + r"(?:\." + _PART + r")*")
_REF = re.compile(r"leanref-[0-9a-f]{64}")
_HEAD = re.compile(r"new|[0-9a-f]{64}")
_FIELDS = ("name", "seq", "ref", "action", "actor", "reason", "utc", "previous", "hash")
_SCHEMA = (
    """CREATE TABLE name_head(
       name TEXT PRIMARY KEY, seq INTEGER NOT NULL CHECK(seq>0), hash TEXT NOT NULL
       ) WITHOUT ROWID""",
    """CREATE TABLE name_log(
       name TEXT, seq INTEGER CHECK(seq>0), ref TEXT NOT NULL, action TEXT NOT NULL,
       actor TEXT NOT NULL, reason TEXT NOT NULL, utc TEXT NOT NULL,
       previous TEXT NOT NULL, hash TEXT NOT NULL, PRIMARY KEY(name,seq)
       ) WITHOUT ROWID""",
    """CREATE TRIGGER name_log_no_update BEFORE UPDATE ON name_log
       BEGIN SELECT RAISE(ABORT,'name_log is append-only'); END""",
    """CREATE TRIGGER name_log_no_delete BEFORE DELETE ON name_log
       BEGIN SELECT RAISE(ABORT,'name_log is append-only'); END""",
    # SQLite REPLACE can bypass delete triggers when recursive_triggers is off.
    """CREATE TRIGGER name_log_no_replace BEFORE INSERT ON name_log
       WHEN EXISTS (SELECT 1 FROM name_log WHERE name=NEW.name AND seq=NEW.seq)
       BEGIN SELECT RAISE(ABORT,'name_log is append-only'); END""",
)


def _text(value, field, size):
    if (type(value) is not str or not 0 < len(value) <= size or not value.strip()
            or not value.isprintable()):
        raise ValueError(f"Invalid {field}, expected 1 to {size} printable characters")


def _name(name):
    _text(name, "name", 2048)
    if not _NAME.fullmatch(name):
        raise ValueError("Expected a Lean name with nonempty identifier components")


def _fields(ref, action, actor, reason):
    if type(action) is not str or action not in ACTIONS:
        raise ValueError("Expected naming action " + ", ".join(ACTIONS))
    if type(ref) is not str or not (_REF.fullmatch(ref) or (action in ("draft", "reopen") and ref == "")):
        raise ValueError("Expected a leanref- reference, or an empty ref for draft or reopen")
    _text(actor, "actor", 256)
    _text(reason, "reason", 8192)


def _hash(values):
    return digest(encode(["lean-name-log-v1", *values]).encode())


@contextmanager
def _transaction(db, write=False):
    # Standalone writers serialize *before* inspecting the head. A caller's
    # transaction owns its commit and must survive errors in the inner write.
    nested = db.in_transaction
    db.execute("SAVEPOINT naming" if nested else "BEGIN IMMEDIATE" if write else "BEGIN")
    try:
        yield
        db.execute("RELEASE naming" if nested else "COMMIT")
    except BaseException:
        if db.in_transaction:
            if nested:
                db.execute("ROLLBACK TO naming")
                db.execute("RELEASE naming")
            else:
                db.execute("ROLLBACK")
        raise


def _installed(db):
    count, = db.execute("""SELECT count(*) FROM main.sqlite_schema
        WHERE type='table' AND name IN ('name_head','name_log')""").fetchone()
    if count == 1:
        raise ValueError("Incomplete naming history schema")
    return bool(count)


def _scan(db, name, limit=0, offset=0):
    """Validate every event even for a short page. Retain only the requested page."""
    result = dict(name=name, head="new", count=0, current=None)
    entries = []
    if not _installed(db):
        return result, entries
    head = db.execute("SELECT seq,hash FROM main.name_head WHERE name=?", (name,)).fetchone()
    if head:
        result.update(count=head[0], head=head[1])
    seq, token = result["count"], result["head"]
    if type(seq) is not int or (head and seq < 1):
        raise ValueError("Invalid naming history head")
    decided = False
    rows = db.execute("""SELECT name,seq,ref,action,actor,reason,utc,previous,hash
        FROM main.name_log WHERE name=? ORDER BY seq DESC""", (name,))
    for position, row in enumerate(rows):
        if (seq < 1 or row[1] != seq or row[8] != token or
                not all(type(x) is str for x in row[2:]) or _hash(row[:8]) != token):
            raise ValueError(f"Broken naming history for {name} at event {seq}")
        _fields(*row[2:6])
        if not row[6].endswith("Z") or datetime.fromisoformat(row[6]).tzinfo != timezone.utc:
            raise ValueError("Invalid naming history timestamp")
        if not decided and row[3] not in _NONDECISIONS:
            decided = True
            if row[3] != "reopen":
                result["current"] = dict(zip(_FIELDS, row))
        if offset <= position < offset + limit:
            entries.append(dict(zip(_FIELDS, row)))
        seq, token = seq - 1, row[7]
    if seq != 0 or token != "new":
        raise ValueError(f"Incomplete naming history for {name}")
    return result, entries


def verify(db, name):
    """Report the verified head and latest decision, including on a read-only catalogue."""
    _name(name)
    with _transaction(db):
        result, _ = _scan(db, name)
    return dict(result, ok=True)


def history(db, name, limit=20, offset=0):
    """Newest entries first. Proposals leave the current decision in force."""
    # An imported constant can contain generated numeric components. Permit
    # exact lookups even when the spelling is unsuitable for a human proposal.
    _text(name, "name", 2048)
    if type(limit) is not int or not 1 <= limit <= 100 or type(offset) is not int or not 0 <= offset < 2**63:
        raise ValueError("Expected limit 1..100 and nonnegative offset")
    with _transaction(db):
        result, entries = _scan(db, name, limit, offset)
    return dict(result, entries=entries, limit=limit, offset=offset)


def record(db, *, name, ref, action, actor, reason, expected):
    """Append only at an explicitly observed head. Use 'new' for the first event."""
    _name(name)
    _fields(ref, action, actor, reason)
    if type(expected) is not str or not _HEAD.fullmatch(expected):
        raise ValueError("Expected the current naming head or 'new'")
    with _transaction(db, write=True):
        if not _installed(db):
            for statement in _SCHEMA:
                db.execute(statement)
        result, _ = _scan(db, name)
        if expected != result["head"]:
            raise ValueError(f"Stale naming head for {name}. Read history before retrying.")
        seq = result["count"] + 1
        utc = datetime.now(timezone.utc).isoformat(timespec="microseconds").replace("+00:00", "Z")
        values = (name, seq, ref, action, actor, reason, utc, expected)
        token = _hash(values)
        entry = dict(zip(_FIELDS, (*values, token)))
        inserted = db.execute("INSERT INTO main.name_log VALUES(?,?,?,?,?,?,?,?,?)", (*values, token))
        if inserted.rowcount != 1:
            raise ValueError("Naming event was not appended")
        if seq == 1:
            changed = db.execute("INSERT INTO main.name_head VALUES(?,?,?)", (name, seq, token))
        else:
            changed = db.execute("""UPDATE main.name_head SET seq=?,hash=?
                WHERE name=? AND seq=? AND hash=?""", (seq, token, name, seq-1, expected))
        if changed.rowcount != 1:
            raise ValueError("Naming head changed while recording")
        if action not in _NONDECISIONS:
            result["current"] = None if action == "reopen" else entry
        return dict(result, head=token, count=seq, entry=entry)
