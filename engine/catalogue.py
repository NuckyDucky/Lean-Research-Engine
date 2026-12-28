"""Private incremental snapshots of the declaration catalogue. Standard library only."""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, contextmanager
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import stat
import tempfile
import time
import zlib

BLOCK = 2 * 1024 * 1024
CONTROL = "backup-control"
VAULT = "catalogue.sqlite3"


def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def regular(s):
    if not stat.S_ISREG(s.st_mode) or getattr(s, "st_file_attributes", 0) & 1024:
        raise ValueError("Only regular files can be backed up")


def safe(name):
    if not isinstance(name, str) or not name or name.startswith("/") or "\\" in name or ":" in name or "\0" in name:
        raise ValueError("Unsafe catalogue path")
    for part in name.split("/"):
        if not part or part.endswith((" ", ".")) or (os.name == "nt" and Path(part).is_reserved()):
            raise ValueError(f"Unsafe catalogue path {name!r}")
    return name


def separate(a, b):
    a, b = a.resolve(), b.resolve()
    if a.is_relative_to(b) or b.is_relative_to(a):
        raise ValueError(f"Overlapping directories {a} and {b}")


@contextmanager
def lock(path):
    """A kernel-held lock released automatically on process exit."""
    with path.open("a+b") as f:
        f.seek(0)
        try:
            if os.name == "nt":
                import msvcrt
                msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            raise BlockingIOError(f"Already running for {path.parent}") from exc
        yield


def readonly(path):
    regular(path.lstat())
    return sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=30)


def progress(phase):
    import sys
    print(time.strftime("%H:%M:%S"), phase, file=sys.stderr, flush=True)


def generation(data, extras=()):
    with closing(readonly(data / "research.db")) as con:
        con.execute("BEGIN")
        rows = con.execute("SELECT label,rev,origin,stamp FROM snapshot ORDER BY label").fetchall()
        states = con.execute("SELECT key,value FROM state WHERE key GLOB 'project-pin:*' "
                             "OR key GLOB 'direct-graph:*' OR key GLOB 'proof-links:*' "
                             "OR key GLOB 'computed-axioms:*' ORDER BY key").fetchall()
        if con.execute("SELECT 1 FROM sqlite_schema WHERE name='name_publication'").fetchone():
            states.append(con.execute("SELECT 'names',count(*),max(id) FROM name_publication").fetchone())
        if con.execute("SELECT 1 FROM sqlite_schema WHERE name='name_head'").fetchone():
            states.extend(con.execute("SELECT name,seq,hash FROM name_head ORDER BY name"))
        for table in ("shared_item","shared_assignment","shared_feedback","target_event"):
            if con.execute("SELECT 1 FROM sqlite_schema WHERE name=?", (table,)).fetchone():
                if table=="shared_item":
                    states.extend(con.execute("""SELECT id,created,accepted,withdrawn,pruned,expires
                        FROM shared_item ORDER BY id"""))
                else:
                    states.append((table, *con.execute("SELECT count(*),max(id) FROM "+table).fetchone()))
    paths = [data / "projects/roots.json", *sorted(data.glob("*.json")), *map(Path, extras)]
    for other in sorted(data.glob("*.db")):
        if other.name != "research.db":
            paths.extend((other, Path(str(other)+"-wal")))
    marks = [(str(p), p.stat().st_mtime_ns, p.stat().st_size) for p in paths if p.is_file()]
    return sha(encode([rows, states, marks]))


def snapshot_db(path, target):
    with closing(readonly(path)) as src, closing(sqlite3.connect(target)) as dst:
        src.execute("BEGIN")
        src.execute("SELECT count(*) FROM sqlite_master").fetchone()
        dst.execute("PRAGMA synchronous=OFF")  # disposable staging file
        src.backup(dst, pages=8192, sleep=.05)
        dst.execute("PRAGMA journal_mode=DELETE").fetchone()


def ignored(parent, name):
    if name.startswith((".project-", ".lean-link-")) or name.endswith((".updated", ".lock")):
        return True
    if parent in {"projects/graphs", "projects/edge-worker", "bulk", ""} and len(name) == 11 and name.startswith("tmp"):
        return True
    if parent == "bulk/live27" and name.startswith("working-"):
        return True
    if parent.startswith("projects/reproduced") and name.startswith("private-"):
        return True
    if parent == "lean-cache" and name.startswith("lean-") and "." not in name:
        return True
    if not parent and name in {CONTROL, "collaboration", "bench", "build", "wheels", "wheel-long-path",
                               "lean_research_engine.egg-info", "isolated", "codex-schema"}:
        return True
    if parent in {"projects", "live27", "projects/graphs"} and name in {
            "enabled", "activity", "launch", "rescan", "status.json", "worker.log", "writer.lock"}:
        return True
    if parent == "projects" and (name == "staging" or name.startswith((".check-", "handoff-", "weighted-"))):
        return True
    return name.endswith((".tmp", ".db-wal", ".db-shm", ".db-journal",
                          ".sqlite-wal", ".sqlite-shm", ".sqlite-journal")) or name == "__pycache__"


def identity(s):
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def check_sidecars(path):
    # Only top-level .db files are allowed to have live journals. In particular
    # immutable graph caches are byte-pinned and must never be reserialized.
    if path.suffix.lower() in {".db", ".sqlite", ".sqlite3"}:
        for suffix in ("-wal", "-journal"):
            journal = Path(str(path) + suffix)
            if journal.exists() and journal.stat().st_size:
                raise ValueError(f"Active external database {path}. Checkpoint it before backup.")


def inventory(data, extras):
    dirs, groups = [], {}
    def add(path, name, s):
        regular(s)
        if path.parent != data or path.suffix != ".db":
            check_sidecars(path)
        key = (s.st_dev, s.st_ino) if s.st_ino else name
        item = groups.setdefault(key, [path, identity(s), []])
        if item[1] != identity(s):
            raise ValueError(f"Source changed during inventory: {name}")
        item[2].append(name)

    def walk(path, parent):
        with os.scandir(path) as it:
            entries = sorted(it, key=lambda e: e.name)
        for entry in entries:
            if ignored(parent, entry.name):
                continue
            name = parent + "/" + entry.name if parent else entry.name
            safe(entry.name)
            s = os.stat(entry.path, follow_symlinks=False)
            if stat.S_ISDIR(s.st_mode) and not getattr(s, "st_file_attributes", 0) & 1024:
                dirs.append(name)
                walk(entry.path, name)
            else:
                add(Path(entry.path), name, s)
    walk(data, "")
    if extras:
        if "external-evidence" not in dirs:
            dirs.append("external-evidence")
        for i, path in enumerate(extras):
            p = Path(path)
            name = f"external-evidence/{i:04d}-{safe(p.name)}"
            while (data / name).exists():
                name += ".extra"
            add(p, name, p.lstat())
    return dirs, groups.values()


def pack(block):
    compressed = zlib.compress(block, 1)
    return (1, compressed) if len(compressed) < len(block) else (0, block)


def latest(con, number=None):
    row = con.execute("SELECT id,digest,body FROM snapshots WHERE ? IS NULL OR id=? ORDER BY id DESC LIMIT 1",
                      (number, number)).fetchone()
    if not row:
        raise ValueError("Snapshot unavailable")
    if sha(row[2]) != row[1]:
        raise ValueError("Manifest checksum mismatch")
    obj = json.loads(zlib.decompress(row[2]))
    if obj["format"] != 1:
        raise ValueError("Unsupported backup format")
    return row[0], obj


def backup(data, vault, extras=(), full=False):
    start = time.perf_counter()
    data, vault = data.resolve(), vault.resolve()
    separate(data, vault)
    fingerprint = generation(data, extras)
    for p in extras:
        separate(Path(p), vault)
    vault.mkdir(parents=True, exist_ok=True, mode=0o700)
    if (vault / VAULT).exists():
        regular((vault / VAULT).lstat())
    with lock(vault / "writer.lock"), closing(sqlite3.connect(vault / VAULT, timeout=60)) as con:
        con.executescript("""
        CREATE TABLE IF NOT EXISTS blocks(h TEXT UNIQUE,codec INTEGER,body BLOB);
        CREATE TABLE IF NOT EXISTS snapshots(id INTEGER PRIMARY KEY,created REAL,digest TEXT,body BLOB);
        """)
        known = {h for h, in con.execute("SELECT h FROM blocks")}
        initial_blocks = len(known)
        checked = set()
        prior = {}
        if not full and con.execute("SELECT 1 FROM snapshots LIMIT 1").fetchone():
            _, prev = latest(con)
            prior = {tuple(sig): chunks for sig, names, chunks in prev["files"] if sig[1]}
            del prev
        with tempfile.TemporaryDirectory(dir=vault, prefix="snapshot-") as temp:
            dbs = {}
            for p in data.glob("*.db"):
                progress("Taking online snapshot of " + p.name)
                dbs[p] = Path(temp) / p.name
                snapshot_db(p, dbs[p])
            progress("Enumerating file identities")
            dirs, groups = inventory(data, extras)
            files = []
            names_count = logical = physical = added = reused = 0
            pending = deque()
            def flush():
                nonlocal added
                h, job = pending.popleft()
                codec, packed = job.result()
                con.execute("INSERT OR REPLACE INTO blocks VALUES(?,?,?)", (h, codec, packed))
                added += len(packed)
                if con.total_changes % 256 == 0:
                    con.commit()
            progress(f"Saving {len(groups)} distinct files")
            with ThreadPoolExecutor(max_workers=min(6, os.cpu_count() or 2)) as pool:
                for path, sig, names in sorted(groups, key=lambda item: item[0].suffix not in {'.json', '.log', '.txt'}):
                    source = dbs.get(path, path)
                    if source != path:
                        sig = identity(source.stat())
                        sig[1] = 0
                    names_count += len(names)
                    physical += sig[2]
                    logical += len(names) * sig[2]
                    chunks = prior.get(tuple(sig))
                    if chunks is not None and all(h in known for h in chunks):
                        reused += 1
                    else:
                        chunks = []
                        with source.open("rb") as f:
                            while block := f.read(BLOCK):
                                h = sha(block)
                                chunks.append(h)
                                if full and h in known and h not in checked:
                                    checked.add(h)
                                    row = con.execute("SELECT codec,body FROM blocks WHERE h=?", (h,)).fetchone()
                                    try:
                                        unpack(row, h)
                                    except (ValueError, zlib.error):
                                        known.remove(h)
                                if h not in known:
                                    checked.add(h)
                                    known.add(h)
                                    pending.append((h, pool.submit(pack, block)))
                                    if len(pending) >= 16:
                                        flush()
                        if source == path:
                            check_sidecars(path)
                        after = identity(source.lstat())
                        if source != path:
                            after[1] = 0
                        if after != sig:
                            raise ValueError(f"Changed while copying: {names[0]}")
                    files.append([sig, names, chunks])
                    if len(files) % 5000 == 0:
                        progress(f"Saved {len(files)} distinct files")
                while pending:
                    flush()
            con.commit()
        stats = dict(paths=names_count, files=len(files), hardlinks=names_count-len(files),
                     logical_bytes=logical, distinct_bytes=physical, new_stored_bytes=added,
                     cached_files=reused, existing_blocks=initial_blocks, generation=fingerprint)
        manifest = dict(format=1, dirs=dirs, files=files, stats=stats, extras=list(map(str, extras)))
        validate(manifest)
        payload = zlib.compress(encode(manifest), 1)
        number = con.execute("INSERT INTO snapshots(created,digest,body) VALUES(?,?,?)",
                             (time.time(), sha(payload), payload)).lastrowid
        con.commit()
        return dict(snapshot=number, seconds=round(time.perf_counter()-start, 3),
                    vault_bytes=(vault / VAULT).stat().st_size, **stats)


def validate(manifest):
    dirs, files = manifest["dirs"], manifest["files"]
    used = set()
    def reserve(name):
        key = os.path.normcase(safe(name))
        if key in used or name.split("/")[0].casefold() == CONTROL.casefold():
            raise ValueError(f"Duplicate or reserved restore path {name}")
        used.add(key)
    for name in dirs:
        reserve(name)
    count = total = logical = 0
    for sig, names, chunks in files:
        if not names or sig[2] < 0 or len(chunks) != (sig[2]+BLOCK-1)//BLOCK:
            raise ValueError("Invalid file descriptor")
        for name in names:
            reserve(name)
            if ignored(*name.rpartition("/")[::2]):
                raise ValueError(f"Unexpected control file {name}")
        count += len(names)
        total += sig[2]
        logical += sig[2]*len(names)
    expected = dict(paths=count, files=len(files), hardlinks=count-len(files),
                    distinct_bytes=total, logical_bytes=logical)
    if any(manifest["stats"][key] != value for key, value in expected.items()):
        raise ValueError("Invalid manifest totals")


def unpack(row, h):
    if not row or row[0] not in (0, 1):
        raise ValueError(f"Missing or invalid block {h}")
    block = zlib.decompress(row[1]) if row[0] else row[1]
    if len(block) > BLOCK or sha(block) != h:
        raise ValueError(f"Corrupt block {h}")
    return block


def stream(con, chunks, pool):
    pending = deque()
    for h in chunks:
        row = con.execute("SELECT codec,body FROM blocks WHERE h=?", (h,)).fetchone()
        pending.append(pool.submit(unpack, row, h))
        if len(pending) == 12:
            yield pending.popleft().result()
    while pending:
        yield pending.popleft().result()


def check_tree(root, obj):
    """Reopen every distinct restored file and check every edge of each link group."""
    checked = 0
    databases = []
    for sig, names, chunks in obj["files"]:
        first = root / names[0]
        s = first.lstat()
        regular(s)
        if s.st_size != sig[2] or s.st_nlink != len(names):
            raise ValueError(f"Wrong file size or link count at {first}")
        with first.open("rb") as f:
            for h in chunks:
                if sha(f.read(BLOCK)) != h:
                    raise ValueError(f"Readback failed at {first}")
            if f.read(1):
                raise ValueError(f"Unexpected trailing bytes at {first}")
        for name in names[1:]:
            other = os.stat(os.path.join(root, name), follow_symlinks=False)
            if not os.path.samestat(s, other):
                raise ValueError(f"Wrong file identity at {name}")
        if first.parent == root and first.suffix == ".db":
            databases.append(first)
        checked += len(names)
    for path in databases:
        progress(f"SQLite quick check of {path.name}")
        with closing(sqlite3.connect(path.as_uri()+"?immutable=1&mode=ro", uri=True)) as db:
            for result in db.execute("PRAGMA quick_check"):
                if result != ("ok",):
                    raise ValueError(f"SQLite quick check failed for {path}: {result}")
    return dict(readback_paths=checked, databases_checked=len(databases))


def recover(vault, dest=None, number=None):
    """Check an entire snapshot and optionally restore into a fresh sibling staging tree."""
    start = time.perf_counter()
    vault = vault.resolve()
    if dest is not None:
        dest = dest.absolute()
        separate(vault, dest)
        if os.path.lexists(dest):
            raise FileExistsError(dest)
        dest.parent.mkdir(parents=True, exist_ok=True)
    with closing(readonly(vault / VAULT)) as con:
        number, obj = latest(con, number)
        validate(obj)
        result = dict(snapshot=number, **obj["stats"])
        with tempfile.TemporaryDirectory(dir=dest.parent if dest else None, prefix=".restore-") as tmp:
            root = Path(tmp) / "data"
            if dest:
                root.mkdir(mode=0o700)
                for name in obj["dirs"]:
                    (root / name).mkdir()
            links = 0
            with ThreadPoolExecutor(max_workers=4) as pool:
                for i, (sig, names, chunks) in enumerate(obj["files"], 1):
                    blocks = stream(con, chunks, pool)
                    if dest:
                        primary = root / names[0]
                        with primary.open("xb") as out:
                            length = sum(out.write(b) for b in blocks)
                        os.utime(primary, ns=(sig[3], sig[3]))
                        for name in names[1:]:
                            os.link(primary, os.path.join(root, name))
                            links += 1
                    else:
                        length = sum(len(b) for b in blocks)
                    if length != sig[2]:
                        raise ValueError(f"Wrong size for {names[0]}")
                    if i % 5000 == 0:
                        progress(f"Processed {i} files, created {links} hardlinks")
            if dest:
                result["materialize_seconds"] = round(time.perf_counter()-start, 3)
                progress("Checking restored bytes and hardlink identities")
                result.update(check_tree(root, obj))
                if os.path.lexists(dest):
                    raise FileExistsError(dest)
                root.rename(dest)
                result["target"] = str(dest)
    return dict(result, seconds=round(time.perf_counter()-start, 3))


def main(argv=None):
    p = argparse.ArgumentParser(prog="lean-research catalogue",
        description="Local backups of a trusted catalogue. Keep private vaults outside version control.")
    p.add_argument("--data", type=Path, default=Path(".data"), help="Directory containing research.db")
    p.add_argument("--vault", type=Path, help="Private backup directory, disjoint from --data")
    commands = p.add_subparsers(dest="action", required=True)
    for name, help_text in (("backup", "Save a consistent snapshot"),
                            ("enable", "Watch the catalogue for new revisions")):
        cmd = commands.add_parser(name, help=help_text)
        cmd.add_argument("--include", action="append", default=[], type=Path,
                         help="Additional evidence file, repeatable")
        if name == "backup":
            cmd.add_argument("--full", action="store_true", help="Rehash all files and repair corrupt blocks from the trusted source")
        else:
            cmd.add_argument("--interval", type=int, default=60, help="Seconds between checks")
            cmd.add_argument("--minimum", type=int, default=900, help="Minimum seconds between completed backups")
    for name in ("verify", "restore"):
        cmd = commands.add_parser(name, help="Verify stored blocks" if name == "verify" else "Restore and validate a new directory")
        cmd.add_argument("--snapshot", type=int, help="Defaults to latest completed snapshot")
        if name == "restore":
            cmd.add_argument("target", type=Path)
    info = commands.add_parser('info', help='Inspect one snapshot without restoring it')
    info.add_argument('--snapshot', type=int)
    info.add_argument('--evidence', action='store_true', help='Show private original paths of included evidence')
    for action in ("list", "status", "disable", "watch", "run-once"):
        commands.add_parser(action)
    args = p.parse_args(argv)
    data = args.data.resolve()
    vault = args.vault.resolve() if args.vault else None
    try:
        if args.action in ("list", "restore", "backup", "verify", "enable", "info") and not vault:
            p.error("Pass --vault DIRECTORY before the action")
        if args.action == "backup":
            result = backup(data, vault, [p.absolute() for p in args.include], args.full)
        elif args.action in ("verify", "restore"):
            dest = getattr(args, "target", None)
            if dest:
                separate(data, dest)
            result = recover(vault, dest, args.snapshot)
        elif args.action == "info":
            with closing(readonly(vault / VAULT)) as db:
                number, manifest = latest(db, args.snapshot)
                validate(manifest)
                result = dict(snapshot=number, evidence_count=len(manifest["extras"]), **manifest["stats"])
                if args.evidence:
                    result["evidence"] = [dict(index=i, original=path) for i, path in enumerate(manifest["extras"])]
        elif args.action == "list":
            with closing(readonly(vault / VAULT)) as db:
                result = [dict(snapshot=i, created=t, sha256=h) for i,t,h in db.execute(
                    "SELECT id,created,digest FROM snapshots ORDER BY id DESC")]
        else:
            from .autobackup import control
            result = control(data, vault, args)
        print(encode(result).decode())
        return 0
    except Exception as exc:
        import sys
        print(encode({"error": str(exc)}).decode(), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
