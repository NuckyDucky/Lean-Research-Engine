"""Stream trusted Lean module exports into versioned SQLite snapshots.

Only committed modules count toward a run. File links are swapped in a single
transaction at publication. Unpublished bodies never authorize retrieval.
"""
import hashlib
import json
from functools import lru_cache
from pathlib import Path
import time
import zlib

from .store import checkpoint, digest, encode, peak_mib, snapshot
from . import decl_reuse
from .text import CAMEL, WORDS


SCHEMA = """
CREATE TABLE IF NOT EXISTS bulk_tree(decl INTEGER PRIMARY KEY, packed BLOB);
CREATE VIRTUAL TABLE IF NOT EXISTS bulk_refs USING fts5(
    types, deps, content='', detail=column, tokenize='ascii');
CREATE TABLE IF NOT EXISTS bulk_module(
    run TEXT, module TEXT, body INTEGER, count INTEGER, bytes INTEGER, hash TEXT,
    path TEXT, PRIMARY KEY(run,module)) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS small_lean ON body(format) WHERE format='lean';
"""


def present(db):
    return bool(db.execute("SELECT 1 FROM sqlite_schema WHERE name='bulk_tree'").fetchone())


@lru_cache(maxsize=32768)
def ref(name):
    """One FTS token even for names containing quoted Unicode punctuation."""
    return "x" + name.encode().hex()


@lru_cache(maxsize=32768)
def word_parts(s):
    return tuple(part.casefold() for part in (s, *CAMEL.split(s)) if part)


def words(s):
    """Same terms as text.words, avoiding repeated splits of printed constants."""
    return " ".join(dict.fromkeys(part for w in dict.fromkeys(WORDS.findall(s))
                                  for part in word_parts(w)))


def tree_at(db, ident):
    record = db.execute("SELECT packed FROM bulk_tree WHERE decl=?", (ident,)).fetchone()
    return json.loads(zlib.decompress(record[0])) if record and record[0] is not None else None


def manifest(folder, offset=0):
    """Read complete lines only, allowing a concurrently appending producer."""
    path = folder/"manifest.jsonl"
    if not path.exists():
        return
    with path.open("rb") as fp:
        fp.seek(offset)
        while raw := fp.readline():
            if not raw.endswith(b"\n"):
                break
            entry = json.loads(raw)
            # Lean serializes UInt64 file lengths as decimal strings.
            size = entry["bytes"]
            if isinstance(size, str) and size.isascii() and size.isdecimal():
                entry["bytes"] = int(size)
            if type(entry["bytes"]) is not int or entry["bytes"] < 0:
                raise ValueError("Invalid module byte count")
            yield fp.tell(), entry


def plan_info(folder):
    plan = json.loads((folder/"plan.json").read_bytes())
    modules = plan["modules"]
    if not isinstance(modules, list) or not modules or len(set(modules)) != len(modules):
        raise ValueError("Expected a nonempty list of distinct module names")
    if not all(isinstance(m, str) and m and not any(c in m for c in '/\\:\x00') for m in modules):
        raise ValueError("Invalid export module name")
    for field in ("toolchain", "compiler"):
        if not isinstance(plan.get(field), str) or not plan[field]:
            raise ValueError(f"Missing pin {field}")
    return plan


class Loader:
    # A specialized loader may already have its own content addressing scheme.
    share_bodies = True

    def __init__(self, db, folder, label, sources=None, pins=None, *, reuse=True, bindings=None):
        self.db, self.folder, self.label = db, Path(folder).resolve(strict=True), label
        self.started = time.perf_counter()
        self.plan = plan_info(self.folder)
        self.modules = set(self.plan["modules"])
        self.pins = pins or {}
        self.run = digest(encode(["bulk1", label, self.plan, self.pins]).encode())
        self.sources = sources or {}
        self.offset = 0
        self.seen = {}
        self.new = self.loaded = self.raw_bytes = self.reused = self.omitted_trees = 0
        self.ingest_s = 0.0
        self.db.executescript(SCHEMA + decl_reuse.SCHEMA)
        self.reuse = reuse
        self.features = decl_reuse.Features(db, self.plan) if reuse else None
        self.bodies = decl_reuse.BodyIndex(self, bindings)
        self.reused_rows = self.resumed = 0
        self.link_stats = {}
        self.done_info = {r[0]: tuple(r[1:]) for r in db.execute(
            """SELECT m.module,m.path,o.owner,o.token FROM bulk_module m
               LEFT JOIN bulk_origin o ON o.body=m.body WHERE m.run=?""", (self.run,))}
        old = db.execute("SELECT origin,meta FROM snapshot WHERE label=?", (label,)).fetchone()
        if old and (old[0] != "environment" or not json.loads(old[1]).get("bulk")):
            raise ValueError("Refusing to replace a non-bulk snapshot")
        self.done = {r[0]: tuple(r[1:]) for r in db.execute(
            """SELECT m.module,m.count,m.bytes,m.hash,b.digest FROM bulk_module m
               JOIN body b ON b.id=m.body WHERE m.run=?""", (self.run,))}

    def source(self, module):
        return str(self.sources.get(module, "lean://" + module))

    def _address(self, meta, key):
        return decl_reuse.address(self.run, meta, key)

    def _decode(self, line, body, module):
        # The native exporter emits these keys in order. Keep a valid compact
        # array in UTF-8 instead of allocating thousands of short-lived lists.
        # SQLite JSON strips insignificant spaces. Escaped string spellings
        # use the standard encoder below to preserve normalized shape hashes.
        marker = b',"status":"loaded","tree":'
        pos = line.find(marker)
        if pos >= 0:
            start = pos+len(marker)
            end = line.find(b',"type_dependencies":[', start)
            if end>start and line[start:start+1]==b'[' and line[end-1:end]==b']':
                data = line[start:end]
                if b'\\' not in data and self.db.execute(
                        "SELECT json_valid(?)", (data.decode(),)).fetchone()[0]:
                    row = json.loads(line[:start]+b'null'+line[end:])
                    if row.get("type_dependencies") is not None:
                        if b' ' in data or b'\n' in data or b'\t' in data or b'\r' in data:
                            data = self.db.execute("SELECT json(?)", (data.decode(),)).fetchone()[0].encode()
                        return self._record(row, body, module, data)
        return self._record(json.loads(line), body, module)

    def _record(self, row, body, module, compact=None):
        if row.get("status") != "loaded" or row["module"] != module:
            raise ValueError(f"Unexpected extraction record in {module}: {row.get('name')}")
        name, kind, statement = row["name"], row["kind"], row["statement"]
        doc = row.get("doc") or ""
        tree = row.pop("tree", None)
        if tree or compact:
            raw = compact or encode(tree).encode()
            shape = digest(raw)
        else:
            shape = raw = None
            self.omitted_trees += 1
        deps = row.get("dependencies") or []
        types = row.get("type_dependencies")
        if types is None:
            from .structural import walk
            types = sorted({n[1] for n in walk(tree) if n[0] == "const"})
            row["type_dependencies"] = types
        token = cached = None
        if self.features:
            token = self.features.token(name, kind, statement, doc, shape, types, deps, row.get("tree_dag"))
            cached = self.features.find(token, raw is not None)
        if cached:
            terms, packed = cached
            token = None
        else:
            terms = (words(name), words(statement), words(doc))
            packed = zlib.compress(raw, 1) if raw is not None else None
        row["bulk"] = True
        for field in ("source_sha256", "object_sha256"):
            if module in self.plan.get(field, {}):
                row[field] = self.plan[field][module]
        if module in self.sources:
            row["source_match"] = ("module_path" if "source_sha256" not in row else
                                   "sha256_lf" if module in self.pins.get("lf_normalized", ())
                                   else "sha256")
        # Reassemble common fields in Search.get. Avoid paying for a second copy
        # of the pretty-printed type or doc string in every declaration row.
        for key in ("statement", "name", "kind", "doc", "status"):
            row.pop(key, None)
        return ((body, row.get("line") or 0, kind, name, name.rpartition(".")[2], statement,
                 doc, shape, "loaded", encode(row)),
                terms, packed, (" ".join(map(ref, types)), " ".join(map(ref, deps))), token)

    def _insert(self, batch):
        db = self.db
        first = db.execute("SELECT ifnull(max(id),0)+1 FROM decl").fetchone()[0]
        db.executemany("""INSERT INTO decl
            (id,body,line,kind,name,short,statement,doc,shape,status,extra)
            VALUES(?,?,?,?,?,?,?,?,?,?,?)""",
            ((i, *r[0]) for i, r in enumerate(batch, first)))
        db.executemany("INSERT INTO terms(rowid,label,signature,doc) VALUES(?,?,?,?)",
                       ((i, *r[1]) for i, r in enumerate(batch, first)))
        db.executemany("INSERT INTO bulk_tree VALUES(?,?)",
                       ((i, r[2]) for i, r in enumerate(batch, first)))
        db.executemany("INSERT INTO bulk_refs(rowid,types,deps) VALUES(?,?,?)",
                       ((i, *r[3]) for i, r in enumerate(batch, first)))

        if self.features:
            self.features.record(first, batch)

    def _module(self, meta):
        mod = meta["module"]
        if mod not in self.modules or meta["file"] != mod + ".jsonl":
            raise ValueError(f"Unexpected module or filename: {mod}")
        for pin in ("toolchain", "compiler"):
            if meta[pin] != self.plan[pin]:
                raise ValueError(f"Wrong {pin} in {mod}")
        if not isinstance(meta["imports"], list) or not all(isinstance(x, str) for x in meta["imports"]):
            raise ValueError(f"Invalid direct imports in {mod}")
        path = self.folder / meta["file"]
        if not path.resolve().is_relative_to(self.folder) or path.stat().st_size != meta["bytes"]:
            raise ValueError(f"Missing or incomplete export {mod}")
        db = self.db
        if mod in self.seen:
            raise ValueError(f"Duplicate manifest module {mod}")
        if type(meta["count"]) is not int or meta["count"] < 0:
            raise ValueError(f"Invalid count for {mod}")
        if mod in self.done or (self.share_bodies and self.reuse):
            with path.open("rb") as fp:
                checksum = hashlib.file_digest(fp, "sha256").hexdigest()
            key = (meta["count"], meta["bytes"], checksum)
            prior = None
            if mod in self.done:
                path_hint, owner, token = self.done_info.get(mod, (self.source(mod), None, None))
                expected = decl_reuse.address(owner, meta, key) if owner else self._address(meta, key)
                if (path_hint != self.source(mod) or (*key, expected) != self.done[mod]
                        or token is not None and token != self.bodies.token(meta, key)):
                    raise ValueError(f"Content drift in completed module {mod}. Use a new extraction plan.")
                self.resumed += int(mod in self.done_info)
            else:
                prior = self.bodies.candidate(meta, key)
                if prior is not None:
                    db.execute("INSERT INTO bulk_module VALUES(?,?,?,?,?,?,?)",
                               (self.run, mod, prior, *key, self.source(mod)))
            if mod in self.done or prior is not None:
                self.reused += 1
                self.reused_rows += key[0]
                self.seen[mod] = key
                return
        body = db.execute("INSERT INTO body(imports,format) VALUES(?,'bulk')",
                          (encode(meta["imports"]),)).lastrowid
        n, size, sha, batch = 0, 0, hashlib.sha256(), []
        with path.open("rb") as fp:
            for raw in fp:
                sha.update(raw)
                batch.append(self._decode(raw, body, mod))
                n += 1
                size += len(raw)
                if len(batch) >= 512 or size >= 4*1024**2:
                    self._insert(batch)
                    batch.clear()
                    size = 0
            if n != meta["count"] or fp.tell() != meta["bytes"]:
                raise ValueError(f"Export count or length mismatch: {mod}")
        if batch:
            self._insert(batch)
        key = (n, meta["bytes"], sha.hexdigest())
        db.execute("UPDATE body SET digest=? WHERE id=?", (self._address(meta, key), body))
        db.execute("INSERT INTO bulk_module VALUES(?,?,?,?,?,?,?)",
                   (self.run, mod, body, *key, self.source(mod)))
        if self.share_bodies and self.reuse:
            self.bodies.remember(body, meta, key)
        self.seen[mod] = key
        self.new += 1
        self.loaded += n
        self.raw_bytes += meta["bytes"]

    def poll(self, callback=None):
        """Import completed files in bounded transactions. Resume using a fresh Loader."""
        start = time.perf_counter()
        window, count = 0, 0
        try:
            for pos, meta in manifest(self.folder, self.offset):
                if not self.db.in_transaction and meta["module"] not in self.done:
                    self.db.execute("BEGIN IMMEDIATE")
                self._module(meta)
                self.offset = pos
                window += meta["bytes"]
                count += 1
                if window >= 8*1024**2 or count >= 64:
                    if self.features and self.db.in_transaction:
                        self.features.trim()
                    self.db.commit()
                    if callback:
                        callback(self.stats())
                    window, count = 0, 0
            if self.features and self.db.in_transaction:
                self.features.trim()
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise
        finally:
            self.ingest_s += time.perf_counter() - start
        return len(self.seen) == len(self.modules)

    def reuse_stats(self):
        hits = self.features.hits if self.features else 0
        return dict(bodies_reused=self.reused, resumed_modules=self.resumed,
                    body_declarations=self.reused_rows, feature_hits=hits,
                    declarations_reused=self.reused_rows + hits, declarations_indexed=self.loaded - hits,
                    feature_repairs=self.features.invalid if self.features else 0,
                    feature_skipped=self.features.skipped if self.features else 0, **self.link_stats)

    def stats(self):
        return dict(**self.reuse_stats(), label=self.label, expected=len(self.modules), modules=len(self.seen),
                    reused=self.reused, new=self.new, loaded=self.loaded, bytes=self.raw_bytes,
                    tree_omitted=self.omitted_trees, seconds=round(time.perf_counter()-self.started, 3),
                    ingest_s=round(self.ingest_s, 4),
                    peak_mib=peak_mib())

    def publish(self,before_commit=None):
        if self.seen.keys() != self.modules or plan_info(self.folder) != self.plan:
            raise ValueError("Incomplete or changed plan. Existing visible snapshot left untouched.")
        rows = list(self.db.execute("""SELECT module,body,count,hash,path FROM bulk_module
            WHERE run=? ORDER BY module""", (self.run,)))
        if {row[0] for row in rows} != self.modules:
            raise ValueError("Incomplete transactional staging")
        version = digest(encode([self.run, [(r[0], r[3]) for r in rows]]).encode())
        count = sum(r[2] for r in rows)
        meta = dict(bulk=True, run=self.run, compiler=self.plan["compiler"], pins=self.pins,
                    worker_sha256=self.plan.get("worker_sha256"),
                    plan_sha256=digest((self.folder/"plan.json").read_bytes()),
                    manifest_sha256=digest((self.folder/"manifest.jsonl").read_bytes()),
                    modules=len(rows), declarations=count, complete=True)
        if len({r[4] for r in rows}) < len(rows):
            raise ValueError("Ambiguous source paths in module map")
        with self.db:
            sid = snapshot(self.db, self.label, self.folder, rev=version, origin="environment",
                           toolchain=self.plan["toolchain"], meta=meta)
            self.db.execute("DELETE FROM file WHERE snap=?", (sid,))
            self.db.executemany("INSERT INTO file VALUES(?,?,?,?)",
                                ((sid, path, body, module) for module, body, _, _, path in rows))
            from .link_index import refresh, refresh_bulk
            links = (refresh_bulk if self.reuse else refresh)(self.db, sid)
            self.link_stats = dict(reused_scopes=links.get("reused_scopes", 0),
                                   reused_nodes=links.get("reused_nodes", 0))
            checkpoint(self.db, "index-reuse:" + self.label, dict(revision=version, **self.reuse_stats()))
            from .name_index import install
            install(self.db, sid)
            if before_commit is not None:before_commit(self.db,version)
        return dict(self.stats(), complete=True, declarations=count, revision=version)
