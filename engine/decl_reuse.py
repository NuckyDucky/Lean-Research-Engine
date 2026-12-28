"""Reusable index data. A module body belongs to one label and one exact
set of bytes and bindings. Only deterministic features can cross that boundary.
Never borrow provenance, dependencies, axioms or locations from feature hits.
"""
from hashlib import sha256
import json
import unicodedata

from .store import encode, digest

SCHEMA = """
CREATE TABLE IF NOT EXISTS bulk_origin(
    body INTEGER PRIMARY KEY, token BLOB UNIQUE NOT NULL, owner TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS bulk_feature(
    seq INTEGER PRIMARY KEY, token BLOB UNIQUE NOT NULL, decl INTEGER NOT NULL,
    terms BLOB NOT NULL, checksum BLOB NOT NULL);
"""

# Bump when tokenization or canonical type encoding changes.
FORMAT = ("index1", unicodedata.unidata_version)
FEATURE_LIMIT = 131072
TERM_BYTES = 2048
INSERT = "INSERT OR REPLACE INTO bulk_feature(token,decl,terms,checksum) VALUES(?,?,?,?)"


def identity(parts):
    return sha256(json.dumps(parts, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":")).encode()).digest()


def address(run, meta, key):
    return "bulk:" + digest(encode([run, meta["module"], meta["imports"], key]).encode())


class BodyIndex:
    """Map exact inputs to the original immutable body, never its audit."""
    def __init__(self, loader, bindings):
        self.loader = loader
        self.bindings = bindings or {}
        if bindings is not None and set(bindings) != loader.modules:
            raise ValueError("Missing or extra module bindings")
        self.groups = {m:g for g, ms in (loader.pins.get("import_groups") or {}).items()
                       for m in ms}
        self.lf = set(loader.pins.get("lf_normalized", ()))
        self.environment = [loader.plan.get(k) for k in
                            ("toolchain", "compiler", "worker_sha256", "manifest_sha256")]
        self.environment += [loader.pins.get(k) for k in ("project", "compiler", "mathlib")]

    def token(self, meta, key):
        loader, mod = self.loader, meta["module"]
        fields = {k: loader.plan[k][mod] for k in
                  ("source_sha256", "object_sha256", "parts_sha256")
                  if mod in loader.plan.get(k, {})}
        return identity([FORMAT, self.environment, loader.label, mod, self.groups.get(mod),
                         meta["imports"], key, fields, self.bindings.get(mod),
                         mod in loader.sources, loader.source(mod), mod in self.lf])

    def candidate(self, meta, key):
        loader, mod = self.loader, meta["module"]
        row = loader.db.execute("""
            SELECT o.body, o.owner, b.digest, b.imports, m.path, m.count, m.bytes, m.hash,
                   (SELECT count(*) FROM decl WHERE body=o.body)
            FROM bulk_origin o JOIN body b ON b.id=o.body AND b.format='bulk'
            JOIN bulk_module m ON m.run=o.owner AND m.module=? AND m.body=o.body
            WHERE o.token=?""", (mod, self.token(meta, key))).fetchone()
        if row is None:
            return None
        body, owner, stored, imports, path, n, size, h, actual = row
        if (stored != address(owner, meta, key) or imports != encode(meta["imports"])
                or (n, size, h) != key or n != actual or path != loader.source(mod)):
            raise ValueError("Inconsistent indexed module " + mod)
        return body

    def remember(self, body, meta, key):
        self.loader.db.execute("INSERT INTO bulk_origin VALUES(?,?,?)",
                               (body, self.token(meta, key), self.loader.run))


def checksum(token, terms, packed):
    state = sha256(token)
    state.update(len(terms).to_bytes(8, "little"))
    state.update(terms)
    state.update(packed or b"")
    return state.digest()


class Features:
    """Point into bulk_tree instead of caching another copy of packed types.
    Every occurrence still gets its own postings and exact current metadata.
    """
    def __init__(self, db, plan):
        self.db = db
        self.salt = identity([FORMAT, *[plan.get(k) for k in
                             ("compiler", "toolchain", "worker_sha256")]])
        self.hits = 0
        self.invalid = self.skipped = 0

    def token(self, name, kind, statement, doc, shape, types, deps, dag):
        h = sha256(self.salt)
        h.update(encode([name, kind, statement, doc, shape, types, deps, dag]).encode())
        return h.digest()

    def find(self, token, has_tree):
        row = self.db.execute("""
            SELECT f.terms, t.packed, f.checksum FROM bulk_feature f
            JOIN bulk_tree t ON t.decl=f.decl WHERE f.token=?""", (token,)).fetchone()
        if row:
            data, packed, expected = row
            if ((packed is not None) == has_tree and isinstance(data, bytes)
                    and (packed is None or isinstance(packed, bytes))
                    and checksum(token, data, packed) == expected):
                self.hits += 1
                return data.decode().split("\0"), packed
            self.invalid += 1
        return None

    def entry(self, i, terms, packed, token):
        if token is not None:
            data = "\0".join(terms).encode()
            if len(data) <= TERM_BYTES:
                return token, i, data, checksum(token, data, packed)
            self.skipped += 1

    def record(self, first, batch):
        entries = (self.entry(i, terms, packed, token)
                   for i, (_, terms, packed, _, token) in enumerate(batch, first))
        self.db.executemany(INSERT, filter(None, entries))

    def trim(self):
        self.db.execute("""DELETE FROM bulk_feature WHERE seq <=
                           (SELECT max(seq) FROM bulk_feature) - ?""", (FEATURE_LIMIT,))
