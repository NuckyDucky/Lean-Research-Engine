"""Opt-in local worker for trusted catalogues, with no changes to proof queues."""
from contextlib import closing
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import uuid

from .catalogue import CONTROL, VAULT, backup, generation, lock, readonly, separate


def save(path, value):
    temp = path.with_name(uuid.uuid4().hex + ".tmp")
    temp.write_text(json.dumps(value, ensure_ascii=False), "utf8")
    temp.replace(path)


def read(path):
    return json.loads(path.read_text("utf8")) if path.is_file() else {}


def settings(data):
    return data / CONTROL / "settings.json"


def active(data):
    try:
        with lock(data / CONTROL / "monitor.lock"):
            return False
    except BlockingIOError:
        return True


def wake(data):
    if not settings(data).is_file() or active(data):
        return
    opts = (dict(creationflags=subprocess.CREATE_NO_WINDOW | subprocess.DETACHED_PROCESS)
            if os.name == "nt" else dict(start_new_session=True))
    with (data / CONTROL / "watch.log").open("ab") as log:
        return subprocess.Popen([sys.executable, "-B", "-u", "-m", "engine.catalogue",
                                 "--data", str(data), "watch"],
                                cwd=Path(__file__).resolve().parents[1], stdin=subprocess.DEVNULL,
                                stdout=log, stderr=log, **opts).pid


def tick(data, cfg, force=False):
    vault = Path(cfg["vault"])
    extras = cfg["include"]
    current = generation(data, extras)
    stamp, previous, number = 0, None, None
    if (vault / VAULT).is_file():
        with closing(readonly(vault / VAULT)) as db:
            row = db.execute("SELECT id,created FROM snapshots ORDER BY id DESC LIMIT 1").fetchone()
            if row:
                number, stamp = row
                cache = read(data / CONTROL / "last.json")
                if cache.get("snapshot") == number and cache.get("vault") == str(vault) and cache.get("created") == stamp:
                    previous = cache["generation"]
                else:
                    from .catalogue import latest
                    previous = latest(db, number)[1]["stats"]["generation"]
                    save(data / CONTROL / "last.json", dict(snapshot=number, vault=str(vault),
                                                            created=stamp, generation=previous))
    status = dict(snapshot=number, last_completed=stamp, pending=previous != current)
    if not status["pending"]:
        return dict(status, state="current")
    if not force and time.time() < stamp + cfg["minimum"]:
        return dict(status, state="pending", due=stamp+cfg["minimum"])
    report(data, dict(status, state="running"))
    result = backup(data, vault, extras)
    pending = generation(data, extras) != result["generation"]
    return dict(result, last_completed=time.time(), state="pending" if pending else "current", pending=pending)


def report(data, result):
    save(data / CONTROL / "status.json", dict(result, pid=os.getpid(), updated=time.time()))


def run(data, once=False):
    with lock(data / CONTROL / "monitor.lock"):
        while cfg := read(settings(data)):
            try:
                result = tick(data, cfg, once)
            except Exception as exc:
                result = dict(state="retry", error=str(exc), pending=True)
                report(data, result)
                if once:
                    raise
            report(data, result)
            if once:
                return result
            for _ in range(cfg["interval"]):
                if settings(data).is_file() and read(settings(data)) == cfg:
                    time.sleep(1)
                else:
                    break
        return {"state": "disabled"}


def control(data, vault, args):
    path = settings(data)
    if args.action == "enable":
        separate(data, vault)
        if args.interval < 1 or args.minimum < 0:
            raise ValueError("Expected positive polling interval and nonnegative minimum")
        extras = [str(p.absolute()) for p in args.include]
        generation(data, extras)
        for p in extras:
            if not Path(p).is_file():
                raise FileNotFoundError(p)
        path.parent.mkdir(mode=0o700, exist_ok=True)
        save(path, dict(vault=str(vault), interval=args.interval, minimum=args.minimum, include=extras))
        return {"enabled": True, "started": wake(data), "vault": str(vault)}
    if args.action == "disable":
        path.unlink(missing_ok=True)
        return {"enabled": False, "finishing_current_backup": path.parent.exists() and active(data)}
    if args.action == "status":
        cfg = read(path)
        return dict(enabled=bool(cfg), running=path.parent.exists() and active(data),
                    vault=cfg.get("vault"), last_poll=read(path.parent / "status.json"))
    if not path.is_file():
        raise ValueError("Enable automatic backups first")
    return run(data, once=args.action == "run-once")
