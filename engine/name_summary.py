"""Small per-body name lists for cross-profile collision checks.

Build each list from an immutable, published body. Group by the visible files
at query time, so removed names and historical versions cannot inflate counts.
"""
from contextlib import closing
from pathlib import Path
import argparse
import sqlite3
from time import perf_counter

from .store import encode

TABLE = """CREATE TABLE IF NOT EXISTS name_summary(
    body INTEGER PRIMARY KEY, digest TEXT NOT NULL, entries TEXT NOT NULL)"""
ENTRIES = """SELECT json_group_array(json_array(d.name,d.shape))
             FROM decl d INDEXED BY bybody WHERE d.body=?
               AND d.status='loaded' AND d.kind IN ('theorem','lemma')"""
PENDING = """SELECT DISTINCT b.id,b.digest FROM snapshot s
             CROSS JOIN file f CROSS JOIN body b
             LEFT JOIN name_summary n ON n.body=b.id AND n.digest=b.digest
             WHERE s.origin='environment' AND s.id=f.snap AND f.body=b.id
               AND b.digest IS NOT NULL AND n.body IS NULL"""
INSERT = "INSERT OR IGNORE INTO name_summary VALUES(?,?,?)"


def records(db, bodies):
    for body, key in bodies:
        entries, = db.execute(ENTRIES, (body,)).fetchone()
        yield body, key, entries


def install(db, sid):
    if not db.in_transaction:
        raise ValueError("Name summaries require a publication transaction")
    db.execute(TABLE)
    missing = db.execute(PENDING + " AND s.id=?", (sid,)).fetchall()
    db.executemany(INSERT, records(db, missing))


def backfill(db):
    """Read large old exports outside writer transactions. Never change a publication."""
    with db:
        db.execute(TABLE)
    start = perf_counter()
    bodies = db.execute(PENDING).fetchall()
    count = size = declarations = 0
    for i in range(0, len(bodies), 48):
        batch = list(records(db, bodies[i:i+48]))
        with db:
            count += db.executemany(INSERT, batch).rowcount
        size += sum(len(row[2].encode()) for row in batch)
        declarations += sum(db.execute("SELECT json_array_length(?)", (row[2],)).fetchone()[0]
                            for row in batch)
    return dict(seconds=round(perf_counter()-start,3), added_bodies=count, bytes=size,
                declarations=declarations, remaining=len(db.execute(PENDING).fetchall()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", required=True, type=Path)
    parser.add_argument("--apply", required=True, action="store_true")
    args = parser.parse_args()
    uri = args.db.resolve(strict=True).as_uri() + "?mode=rw"
    with closing(sqlite3.connect(uri, uri=True, timeout=5)) as db:
        if db.execute("PRAGMA user_version").fetchone()[0] != 1 or not db.execute(
                "SELECT 1 FROM sqlite_schema WHERE name='name_publication'").fetchone():
            raise ValueError("Expected an existing research database with a naming index")
        print(encode(backfill(db)))
