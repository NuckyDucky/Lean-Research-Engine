"""Exercise installation, CLI and stdio with a disposable catalogue and client home."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]
TOOLS = {"stats", "search", "get", "history", "equivalents", "tree", "context", "compare", "audit", "gap", "resolve"}
NAME = "Smoke.reflexive"


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def smoke(tmp):
    db, home = tmp / "fixture.db", tmp / "client"
    home.mkdir()
    sentinel = b'# existing settings\n'
    (home / "config.toml").write_bytes(sentinel)
    env = dict(os.environ, LEAN_RESEARCH_DB=str(db), CODEX_HOME=str(home),
               HOME=str(tmp), USERPROFILE=str(tmp), XDG_CACHE_HOME=str(tmp))
    env.pop("LEAN_RESEARCH_CONFIG", None)
    install = ["integration/install.py", "--db", str(db), "--codex", "--codex-home", str(home)]

    def run(*args, stdin="", cwd=ROOT):
        proc = subprocess.run([sys.executable, "-E", "-S", "-B", "-X", "utf8", *args],
                              cwd=cwd, env=env, input=stdin, capture_output=True,
                              encoding="utf-8", timeout=30)
        if proc.returncode:
            raise RuntimeError(f"{args} failed ({proc.returncode})\n{proc.stderr or proc.stdout}")
        return proc.stdout

    def cli(*args):
        return json.loads(run("-m", "engine", "--db", str(db), *args))

    guide = cli("guide")
    check(guide["topic"] == "start" and not db.exists(), "Expected offline start guide")
    run(*install)
    check(not db.exists() and list(home.iterdir()) == [home / "config.toml"], "Dry run wrote files")
    run(*install, "--apply")
    settings = {p.name: p.read_bytes() for p in home.iterdir()}
    check(settings["config.toml"].startswith(sentinel), "Client settings lost")
    check(sentinel in settings.values() and "AGENTS.md" in settings, "Expected backup and guide")
    # Archive ingestion skips worktree metadata probes, even inside a Git checkout.
    source = tmp / "fixture.zip"
    with ZipFile(source, "w") as archive:
        archive.writestr("Smoke.lean", "namespace Smoke\ntheorem reflexive (n : Nat) : n = n := rfl\nend Smoke\n")
    cli("index", str(source), "--label", "smoke")
    run(*install, "--apply")
    check(settings == {p.name: p.read_bytes() for p in home.iterdir()}, "Reinstall changed settings")
    hits = cli("search", NAME, "--exact", "--label", "smoke")
    check(db.is_file() and [hit["name"] for hit in hits] == [NAME], hits)

    version = "2025-06-18"
    calls = [
        dict(id=1, method="initialize", params=dict(protocolVersion=version, capabilities={},
                                                   clientInfo=dict(name="smoke", version="1"))),
        dict(method="notifications/initialized"),
        dict(id=2, method="tools/list"),
        dict(id=3, method="tools/call", params=dict(name="stats", arguments=dict(guide="start"))),
        dict(id=4, method="tools/call", params=dict(name="search", arguments=dict(
            query=NAME, exact=True, label="smoke"))),
        dict(id=5, method="tools/call", params=dict(name="get", arguments=dict(
            ident=NAME, label="smoke"))),
    ]
    stream = "".join(json.dumps(dict(jsonrpc="2.0", **call)) + "\n" for call in calls)
    replies = [json.loads(line) for line in run(str(ROOT / "mcp_server.py"), stdin=stream, cwd=tmp).splitlines()]
    check(sorted(r["id"] for r in replies) == [1, 2, 3, 4, 5], replies)
    for reply in replies:
        check(reply["jsonrpc"] == "2.0" and "result" in reply, reply)
    results = {r["id"]: r["result"] for r in replies}
    check(results[1]["protocolVersion"] == version and "tools" in results[1]["capabilities"], results[1])
    names = sorted(t["name"] for t in results[2]["tools"])
    check(sorted(TOOLS) == names, names)
    api = {t["name"]: t["inputSchema"]["properties"] for t in results[2]["tools"]}
    check({"targets","verify_focus","peers","focus","links","joint"} <= api["history"].keys(), api["history"])
    check("claim" not in api["history"] and "share" in api["stats"], "Unexpected assignment API")
    check({"names","share","targets"} <= set(guide["topics"]), guide)

    def payload(i):
        result = results[i]
        check(not result.get("isError"), result)
        return json.loads(result["content"][0]["text"])

    check(payload(3) == guide, "MCP start guide differs from CLI")
    check([hit["id"] for hit in payload(4)] == [hits[0]["id"]], "MCP search differs from CLI")
    decl = payload(5)
    check(decl["id"] == hits[0]["id"] and decl["name"] == NAME, decl)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="lean smoke ") as tmp:
        smoke(Path(tmp).resolve())
    print("PASS: disposable install and reinstall, CLI guide/search, MCP handshake, all 11 tool schemas, stats guide/search/get")
