"""Local opt-in assignment log. All MCP operations are read-only."""
from contextlib import closing
import json
import re
import sqlite3
import time

from .name_log import _transaction
from .store import encode


def parser(commands):
    p = commands.add_parser("targets",help="Find pinned dependency comparisons. See guide targets.")
    p.add_argument("ident")
    p.add_argument("--label")
    p.add_argument("--module",help="Select qualified names from this exact loaded module")
    p.add_argument("--matrix-only",action="store_true",help="Run full audits for explicit roots and focus names only")
    p.add_argument("--peers",nargs="+")
    p.add_argument("--focus",nargs="+")
    p.add_argument("--verify-focus",action="store_true",help="Audit the focus names through imports for every root")
    p.add_argument("--limit",type=int,default=5)
    p.add_argument("--depth",type=int,default=10)
    p.add_argument("--max-nodes",type=int,default=2048)
    p.add_argument("--claim",metavar="AGENT",help="Reserve one open task locally for 30 minutes")
    p = commands.add_parser("target-note",help="Record a finding or release one assignment")
    p.add_argument("task")
    p.add_argument("action",choices=["done","release","blocked"])
    p.add_argument("--actor",required=True)
    p.add_argument("--lease",type=int,required=True)
    p.add_argument("--reason",required=True)
    p = commands.add_parser("target-log",help="Read local findings and assignment history")
    p.add_argument("task",nargs="?")
    p.add_argument("--limit",type=int,default=20)


def _exists(db):
    return db.execute("SELECT 1 FROM sqlite_schema WHERE type='table' AND name='target_event'").fetchone()


def _ensure(db):
    db.execute("""CREATE TABLE IF NOT EXISTS target_event(
        id INTEGER PRIMARY KEY,task TEXT NOT NULL,actor TEXT NOT NULL,action TEXT NOT NULL,
        created INTEGER NOT NULL,expires INTEGER,lease INTEGER,reason TEXT,pins TEXT)""")
    db.execute("CREATE INDEX IF NOT EXISTS target_latest ON target_event(task,id)")


def _last(db,task):
    return db.execute("SELECT * FROM target_event WHERE task=? ORDER BY id DESC LIMIT 1",(task,)).fetchone()


def states(db,tasks):
    if not _exists(db):
        return {}
    now = int(time.time())
    result = {}
    for task in tasks:
        row = _last(db,task)
        if row and (row["action"]=="done" or (row["expires"] or 0)>now):
            result[task] = row["action"]
    return result


def _required(value, maximum, key):
    if type(value)!=str or not value.strip() or len(value)>maximum or "\x00" in value:
        raise ValueError(f"Use a nonempty {key} of at most {maximum} characters")
    return value.strip()


def _validate(db, roots):
    from .names import pin
    for ref in roots:
        pin(db,ref)


def claim(db, report, actor):
    actor = _required(actor,100,"actor")
    if db.in_transaction:
        raise ValueError("Claim requires a fresh transaction")
    roots = [r["ref"] for r in report["roots"]]
    tasks = report["tasks"]
    with _transaction(db,write=True):
        _validate(db,roots)
        _ensure(db)
        now = int(time.time())
        held = states(db,[t["id"] for t in tasks])
        for task in tasks:
            if task["id"] in held:
                continue
            expires = now+1800
            lease = db.execute("""INSERT INTO target_event(task,actor,action,created,expires,pins)
                VALUES(?,?,'claim',?,?,?)""",(task["id"],actor,now,expires,encode(roots))).lastrowid
            return dict(report,tasks=[task],assignment=dict(task=task["id"],actor=actor,lease=lease,
                        expires=expires))
        return dict(report,tasks=[],assignment=None)


def note(db, task, actor, lease, action, reason):
    if type(task)!=str or not re.fullmatch("[0-9a-f]{64}",task) or action not in ("done","release","blocked"):
        raise ValueError("Use the task ID and done, release or blocked")
    actor = _required(actor,100,"actor")
    reason = _required(reason,4000,"reason")
    if db.in_transaction:
        raise ValueError("Assignment update requires a fresh transaction")
    with _transaction(db,write=True):
        now = int(time.time())
        row = _last(db,task) if _exists(db) else None
        if (not row or row["action"]!="claim" or type(lease)!=int or row["id"]!=lease
                or row["actor"]!=actor or row["expires"]<=now):
            raise ValueError("No matching active lease for this task and actor")
        if action=="done":
            _validate(db,json.loads(row["pins"]))
        expires = now+1800 if action=="blocked" else None
        db.execute("""INSERT INTO target_event(task,actor,action,created,expires,lease,reason,pins)
            VALUES(?,?,?,?,?,?,?,?)""",(task,actor,action,now,expires,lease,reason,row["pins"]))
        return dict(task=task,action=action,expires=expires,lease=lease)


def history(db,task=None,limit=20):
    if type(limit)!=int or not 1<=limit<=100:
        raise ValueError("Use a limit in 1..100")
    if task is not None and not re.fullmatch("[0-9a-f]{64}",task):
        raise ValueError("Use the full task ID")
    if not _exists(db):
        return dict(events=[])
    query = "SELECT * FROM target_event "+("WHERE task=? " if task else "")+"ORDER BY id DESC LIMIT ?"
    events = [dict(r) for r in db.execute(query,(task,limit) if task else (limit,))]
    for event in events:
        event["pins"] = json.loads(event["pins"])
    return dict(events=events)


def run(path,command,args):
    from . import Engine
    from .targets import plan
    path = path.resolve(strict=True)
    if command=="target-log":
        with closing(Engine(path,readonly=True)) as reader:
            return history(reader.db,**args)
    if command=="targets":
        actor = args.pop("claim",None)
        if actor is not None:
            if args.get("matrix_only"):
                raise ValueError("Use --claim for discovery tasks only")
            _required(actor,100,"actor")
        with closing(Engine(path,readonly=True)) as reader:
            report = plan(reader,**args)
        if actor is None:
            return report
    with closing(sqlite3.connect(path.as_uri()+"?mode=rw",uri=True,timeout=10)) as db:
        db.row_factory = sqlite3.Row
        if db.execute("PRAGMA user_version").fetchone()[0]!=1:
            raise ValueError("Expected an existing catalogue")
        if command=="target-note":
            return note(db,**args)
        return claim(db,report,actor)
