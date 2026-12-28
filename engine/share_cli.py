"""Local review actions and a strictly read-only MCP surface."""
import json
from pathlib import Path

from . import feedback, review, shared_search, sharing
from .name_log import _transaction

READ = ("find","show","thread","inbox","audit")
READ_DB = (*READ,"init","link","checkout")


def parser(commands):
    p = commands.add_parser("share", help="Local Lean review projects. See Sharing.md")
    subs = p.add_subparsers(dest="operation",required=True)
    def command(op, help, *args):
        cmd = subs.add_parser(op,help=help)
        for k in args:
            cmd.add_argument(k,**({"required":True} if k.startswith("--") else {}))
        return cmd
    command("init","Prepare local drafts and papers folders","project")
    post = command("publish","Publish fixed bytes with an optional current leanref",
                   "project","source","--author","--title")
    post.add_argument("--ref",default="")
    post.add_argument("--paper",default="")
    post.add_argument("--ttl-hours",type=int)
    find = command("find","Search titles, citations and declarations")
    find.add_argument("query",nargs="?",default="")
    find.add_argument("--project")
    show = command("show","Read declarations and optional UTF-8 code pages","item")
    show.add_argument("--include-code",action="store_true")
    show.add_argument("--code-offset",type=int,default=0)
    thread = command("thread","List feedback and resolutions","item")
    inbox = command("inbox","Read feedback and assignments","actor")
    for page in (find,show,thread,inbox):
        page.add_argument("--limit",type=int,default=10)
        page.add_argument("--offset",type=int,default=0)
    command("assign","Assign a task and open a verified hardlink view","item","--actor","--task")
    command("link","Verify an immutable hardlink to a private source snapshot","item")
    command("checkout","Write a fresh draft","item","project","filename")
    comment = command("feedback","Leave feedback or resolve an issue","item","--actor")
    comment.add_argument("kind",choices=feedback.KINDS)
    for k in ("message","target","replacement"):
        comment.add_argument("--"+k,default="")
    audit = command("audit","Audit the current theorem and its imports","item")
    accept = command("accept","Record an owner decision after a full audit",
                     "item","--name","--expected","--actor","--reason")
    for page in (audit,accept):
        page.add_argument("--require",nargs="+")
        page.add_argument("--forbid",nargs="+")
    command("withdraw","Withdraw an unaccepted item","item","--actor")
    command("prune","Remove withdrawn or expired projections and payloads")


def read(engine, data, operation, **args):
    db = engine.db
    with _transaction(db):
        if operation=="find":
            return shared_search.find(db,**args)
        if operation=="show":
            result = shared_search.inspect(db,**args)
            if result.get("accepted") and review.installed(db,"shared_acceptance"):
                row = db.execute("SELECT name,event,report FROM shared_acceptance WHERE item=?",
                                 (args["item"],)).fetchone()
                if row:
                    report = json.loads(row[2])
                    result["decision"] = dict(name=row[0], event=row[1],
                        graph_sha256=report["audit"]["graph_sha256"],
                        require=report["require"], forbid=report["forbid"])
            return result
        if operation=="thread":
            return feedback.thread(db,**args)
        if operation=="inbox":
            result = feedback.inbox(db,**args)
            result["assignments"] = review.assignments(db,**args)
            return result
        if operation=="audit":
            return review.audit_item(engine,data,**args)
    raise ValueError("Choose a read operation from " + ", ".join(READ))


def mcp(engine, share, query="", **args):
    allowed = {"find":{"project"}, "show":{"code_offset","include_code"}, "thread":set(),
               "inbox":set(), "audit":{"require","forbid"}}
    if share not in READ or set(args)-allowed[share]-({"limit","offset"} if share!="audit" else set()):
        raise ValueError("Invalid share query. See Sharing.md.")
    if share!="audit":
        args.setdefault("limit",10)
    key = {"find":"query","inbox":"actor"}.get(share,"item")
    data = Path(engine.db.execute("PRAGMA database_list").fetchone()[2]).parent
    return read(engine,data,share,**{key:query},**args)


def run(engine, data, operation, **args):
    db = engine.db
    if operation in READ:
        return read(engine,data,operation,**args)
    if operation=="init":
        return sharing.init(data,**args)
    if operation=="publish":
        result = sharing.publish(db,data=data,**args)
        try:
            result["links"] = review.links(db,data,result["id"])
        except (ValueError,OSError,KeyError) as err:
            result.update(link_error=str(err), retry="share link "+result["id"])
        return result
    if operation=="checkout":
        return sharing.checkout(db,data=data,**args)
    if operation=="link":
        return review.links(db,data,**args)
    if operation=="assign":
        result = dict(assignment=review.assign(db,**args))
        try:
            result["links"] = review.links(db,data,args["item"])
        except (ValueError,OSError,KeyError) as err:
            result.update(link_error=str(err), retry="share link "+args["item"])
        return result
    if operation=="feedback":
        return feedback.record(db,**args)
    if operation=="accept":
        return review.accept(engine,data,**args)
    if operation=="withdraw":
        return sharing.withdraw(db,**args)
    if operation=="prune":
        return review.prune(db,data)
    raise ValueError("Unknown share action")
