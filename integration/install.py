"""Prepare a local checkout. Global Codex settings change only with --codex --apply."""
import argparse
import codecs
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import sqlite3
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
DB = ROOT / ".data/research.db"
NAME = "lean-research"
BEGIN = "<!-- BEGIN: lean-research -->"
END = "<!-- END: lean-research -->"


def plan(home, database=DB):
    if home.is_symlink() or home.resolve() != home:
        raise ValueError("Use a real Codex home directory")
    config, guide = home/"config.toml", home/"AGENTS.md"
    for path in (config, guide):
        if path.is_symlink() or (path.exists() and (not path.is_file() or path.stat().st_nlink != 1)):
            raise ValueError(f"Expected an ordinary, unlinked file at {path}")
    raw = config.read_bytes() if config.exists() else b""
    doc = guide.read_bytes() if guide.exists() else b""
    parse = lambda data: tomllib.loads(data.decode("utf-8-sig"))
    parsed = parse(raw)
    servers = parsed.setdefault("mcp_servers", {})
    server = dict(command=sys.executable, args=["-B", "-X", "utf8", str(ROOT/"mcp_server.py"), "--db", str(database)],
                  startup_timeout_sec=30.0, tool_timeout_sec=1800.0)
    new = raw
    if NAME in servers:
        if any(servers[NAME].get(k) != server[k] for k in ("command","args")):
            raise ValueError("Different lean-research entry found. Review that entry before changing installs.")
    else:
        servers[NAME] = server
        nl = "\r\n" if b"\r\n" in raw else "\n"
        lines = ["", "[mcp_servers.lean-research]", *(k+" = "+json.dumps(v,ensure_ascii=False) for k,v in server.items()), ""]
        new += nl.join(lines).encode()
        if parse(new) != parsed:
            raise ValueError("Refusing to alter unrelated Codex settings")
    rules = (ROOT/"integration/lean-research.md").read_text("utf8").strip()
    text = doc.decode("utf-8-sig")
    rules = rules.replace("\n","\r\n" if "\r\n" in text else "\n")
    if BEGIN in text or END in text:
        if text.count(BEGIN)!=1 or text.count(END)!=1 or text.index(BEGIN)>text.index(END):
            raise ValueError("Unexpected lean-research instruction markers")
        text = text[:text.index(BEGIN)]+rules+text[text.index(END)+len(END):]
    else:
        text = rules+("\r\n\r\n" if "\r\n" in text else "\n\n")+text
    encoded = (codecs.BOM_UTF8 if doc.startswith(codecs.BOM_UTF8) else b"")+text.encode()
    return [(path,before,after) for path,before,after in ((config,raw,new),(guide,doc,encoded)) if before!=after]


def write(changes):
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    for path,before,_ in changes:
        path.parent.mkdir(parents=True,exist_ok=True)
        if path.exists():
            backup = path.with_name(path.name+".before-lean-research-"+stamp+".bak")
            with os.fdopen(os.open(backup, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as stream:
                stream.write(before)
            if backup.read_bytes()!=before:raise ValueError("Backup verification failed")
            print("Saved",backup)
    for path,before,after in changes:
        tmp = path.with_name(path.name+".lean-research-"+stamp+".tmp")
        with os.fdopen(os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as stream:
            stream.write(after)
        if (path.read_bytes() if path.exists() else b"")!=before or tmp.read_bytes()!=after:
            raise ValueError(f"Concurrent change detected for {path}")
        os.replace(tmp,path)
        if path.read_bytes()!=after:raise ValueError(f"Verification failed for {path}")
        print("Updated",path)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DB, help="Catalogue path (default .data/research.db in the checkout)")
    parser.add_argument("--apply",action="store_true",help="Apply the displayed plan. The default is a dry run.")
    parser.add_argument("--codex",action="store_true",help="Register the global MCP server and managed research instructions.")
    parser.add_argument("--codex-home",type=Path,default=Path(os.environ.get("CODEX_HOME",Path.home()/".codex")))
    args=parser.parse_args()
    sys.path.insert(0,str(ROOT))
    from engine import Engine
    # Verify SQLite build options in memory, even on a dry run.
    probe=Engine(":memory:")
    try:
        probe.db.execute("SELECT json_valid('{}')").fetchone()
    finally:probe.close()
    home=args.codex_home.expanduser().absolute()
    database = args.db.expanduser().absolute()
    changes=plan(home, database) if args.codex else []
    if database.is_symlink() or database.parent.is_symlink():
        raise ValueError("Database path is redirected")
    exists=database.exists()
    if exists and (not database.is_file() or database.stat().st_nlink != 1):
        raise ValueError("Use a regular unlinked database file")
    print("Using",sys.executable,"SQLite",sqlite3.sqlite_version)
    print("Keep existing catalogue" if exists else "Initialize empty catalogue",database)
    for path,_,_ in changes:print("Planned update",path)
    if args.codex and not changes:print("Codex configuration already matches")
    if not args.apply:
        print("Dry run. Pass --apply to make changes.")
        return
    if not exists and any(Path(str(database)+suffix).exists() for suffix in ("-wal","-shm","-journal")):
        raise ValueError("Restore the missing database and journal together before installing")
    db=Engine(database,readonly=exists)
    try:db.db.execute("SELECT 1 FROM snapshot LIMIT 1").fetchall()
    finally:db.close()
    write(changes)
    if args.codex and plan(home, database):raise ValueError("Installation did not verify")
    print("Ready. Run python -B -m engine guide")


if __name__=="__main__":
    main()
