"""Exercise the real background worker and recover two revisions in a disposable tree."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]


def cli(*args):
    proc = subprocess.run([sys.executable, "-B", "-X", "utf8", "-m", "engine", *args],
                          cwd=ROOT, capture_output=True, encoding="utf8", timeout=60)
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    return json.loads(proc.stdout)


def require(condition, problem):
    if not condition:
        raise ValueError(problem)


def drill(root):
    data = root / "index"
    vault = root / "vault"
    cat = ["catalogue", "--data", data, "--vault", vault]
    archive = root / "source.zip"

    def index(name):
        with ZipFile(archive, "w") as z:
            z.writestr("Demo.lean", f"namespace Demo\ntheorem {name} (n : Nat) : n = n := rfl\nend Demo\n")
        return cli("--db", data / "research.db", "index", archive, "--label", "sample")

    def await_snapshot(n):
        deadline = time.monotonic()+45
        while time.monotonic() < deadline:
            poll = cli(*cat, "status")["last_poll"]
            if poll.get("error"):
                raise RuntimeError(poll["error"])
            if poll.get("snapshot") == n and poll["state"] == "current":
                return
            time.sleep(.2)
        raise TimeoutError(f"Waiting for snapshot {n}")

    def stop():
        cli(*cat, "disable")
        deadline = time.monotonic()+15
        while cli(*cat, "status")["running"]:
            if time.monotonic() > deadline:
                raise TimeoutError("Worker failed to stop")
            time.sleep(.2)

    index("first")
    payload = data / "demo.bin"
    payload.write_bytes(b"data" * 250000)
    os.link(payload, data / "second-name.bin")
    start = time.perf_counter()
    try:
        cli(*cat, "enable", "--interval", "1", "--minimum", "0")
        await_snapshot(1)
        first = time.perf_counter()
        index("second")
        await_snapshot(2)
        second = time.perf_counter()
        time.sleep(1.2)
        require(len(cli(*cat, "list")) == 2, "Unchanged generation produced a duplicate")
        # Simulate a reboot with settings intact and no process.
        settings = data / "backup-control/settings.json"
        saved = settings.read_bytes()
        stop()
        settings.write_bytes(saved)
        cli("--db", data / "research.db", "search", "Demo.second", "--exact", "--label", "sample")
        deadline = time.monotonic()+15
        while not cli(*cat, "status")["running"]:
            if time.monotonic() > deadline:
                raise TimeoutError("Catalogue access did not restart the monitor")
            time.sleep(.2)
        await_snapshot(2)
        require(len(cli(*cat, "list")) == 2, "Restart produced a duplicate")
    finally:
        stop()

    receipts = []
    for i, name in enumerate(("first", "second"), 1):
        dest = root / f"restore-{i}"
        result = cli(*cat, "restore", dest, "--snapshot", str(i))
        require((dest / "demo.bin").samefile(dest / "second-name.bin"), "Wrong link group")
        require(not (dest / "demo.bin").samefile(payload), "Link into live catalogue")
        require(not (dest / "backup-control").exists(), "Unexpected monitor state")
        hits = cli("--db", dest / "research.db", "search", "Demo."+name, "--exact", "--label", "sample")
        require(len(hits) == 1 and hits[0]["name"] == "Demo."+name, "Wrong recovered revision")
        receipts.append({k:result[k] for k in ("snapshot","paths","hardlinks","new_stored_bytes","seconds")})
    return dict(verified=True, restart=True, first_seconds=round(first-start, 3),
                update_seconds=round(second-first, 3), recovered=receipts)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="catalogue drill ") as tmp:
        print(json.dumps(drill(Path(tmp).resolve())))
