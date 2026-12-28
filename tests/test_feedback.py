"""Temporary SQLite fixtures for local voting and author inboxes."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import sqlite3
import tempfile
from threading import Barrier
import unittest
from unittest.mock import patch

from engine import feedback
from engine.store import connect


ITEM, OTHER, THIRD, EXPIRED, WITHDRAWN, UNKNOWN = (c * 64 for c in "abcdef")


class Feedback(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parents[1])
        self.addCleanup(scratch.cleanup)
        self.path = Path(scratch.name) / "catalogue.db"
        self.db = connect(self.path)
        self.addCleanup(self.db.close)
        with self.db:
            self.db.execute("""CREATE TABLE shared_item(
                id TEXT PRIMARY KEY, project TEXT, author TEXT, expires REAL, withdrawn REAL)""")
            self.db.executemany("INSERT INTO shared_item VALUES(?,?,?,?,?)", [
                (ITEM, "One", "Owner", 10**12, None), (OTHER, "Two", "Owner", 10**12, None),
                (THIRD, "One", "Another", 10**12, None), (EXPIRED, "One", "Owner", 1, None),
                (WITHDRAWN, "One", "Owner", 10**12, 1)])

    def add(self, kind, actor="Reader", item=ITEM, **fields):
        return feedback.record(self.db, item=item, actor=actor, kind=kind, **fields)

    def test_current_votes_and_full_history(self):
        for actor in ("Owner", "owner", "Ｏwner"):
            with self.assertRaisesRegex(ValueError, "cannot vote"):
                self.add("up", actor)
        self.add("up")
        self.add("up", "Reader")
        self.add("down", "Other")
        self.add("comment", message="This is independent of the vote")
        self.assertEqual(feedback.summary(self.db, ITEM),
                         dict(item=ITEM, up=1, down=1, score=0, comments=1,
                              events=4, issues=0, open_issues=0))
        self.assertEqual(self.add("down", "reader")["summary"]["score"], -2)
        self.assertEqual(self.add("clear")["summary"]["score"], -1)
        thread = feedback.thread(self.db, ITEM)
        self.assertEqual([e["kind"] for e in thread["entries"]],
                         ["clear", "down", "comment", "down", "up", "up"])
        self.assertEqual(feedback.inbox(self.db, "Owner")["count"], 1)
        self.assertEqual(feedback.summary(self.db, OTHER)["events"], 0)

    def test_per_author_delivery_resolution_and_replacement(self):
        initial = self.add("bad_link", target="Old.proof", replacement=THIRD)["entry"]
        fix = self.add("correction", item=OTHER, message="Check the target.\nUse New.proof.")["entry"]
        comment = self.add("comment", message="Could you clarify?")["entry"]
        self.add("bad_link", item=THIRD)
        self.assertEqual(feedback.inbox(self.db, "Another")["count"], 1)
        self.assertEqual(feedback.inbox(self.db, "Reader")["count"], 0)
        box = feedback.inbox(self.db, "Owner", limit=2, offset=1)
        self.assertEqual(box["count"], 3)
        self.assertEqual([e["id"] for e in box["entries"]], [fix["id"], initial["id"]])
        self.assertEqual(box["entries"][0]["project"], "Two")
        self.assertTrue(box["entries"][1]["replacement_active"])
        for actor, event in (("Reader", initial), ("owner", initial), ("Owner", fix), ("Owner", comment)):
            with self.assertRaises(ValueError):
                self.add("resolved", actor, target=event["id"])
        self.assertEqual(feedback.summary(self.db, ITEM)["open_issues"], 1)
        resolved = self.add("resolved", "Owner", target=str(initial["id"]), message="Fixed")
        self.assertEqual(resolved["summary"]["open_issues"], 0)
        with self.assertRaisesRegex(ValueError, "open issue"):
            self.add("resolved", "Owner", target=initial["id"])
        self.assertEqual(feedback.inbox(self.db, "Owner")["entries"][-1]["resolved_by"],
                         resolved["entry"]["id"])
        with self.db:
            self.db.execute("UPDATE shared_item SET withdrawn=1 WHERE id=?", (THIRD,))
        self.assertFalse(feedback.thread(self.db, ITEM)["entries"][-1]["replacement_active"])
        self.assertEqual(feedback.inbox(self.db, "Another")["count"], 0)

    def test_expired_and_withdrawn_blocks_threads_and_resolution(self):
        issue = self.add("bad_link")["entry"]
        other = self.add("correction", item=OTHER, message="Wrong formula")["entry"]
        with self.db:
            self.db.execute("UPDATE shared_item SET expires=50 WHERE id=?", (ITEM,))
            self.db.execute("UPDATE shared_item SET withdrawn=1 WHERE id=?", (OTHER,))
        with patch("engine.feedback.time.time", return_value=50):
            for event in (issue, other):
                item = event["item"]
                with self.assertRaisesRegex(ValueError, "active"):
                    self.add("resolved", "Owner", item, target=event["id"])
                self.assertEqual(feedback.summary(self.db, item)["events"], 0)
                self.assertEqual(feedback.thread(self.db, item)["count"], 0)
            self.assertEqual(feedback.inbox(self.db, "Owner")["entries"], [])
        self.assertEqual(self.db.execute("SELECT count(*) FROM shared_feedback").fetchone()[0], 2)

    def test_input_limits_and_inactive_items(self):
        for item in (EXPIRED, WITHDRAWN, UNKNOWN, ITEM.upper(), "", None):
            with self.assertRaises(ValueError):
                self.add("up", item=item)
            if item != "":  # The empty string explicitly omits a replacement.
                with self.assertRaises(ValueError):
                    self.add("bad_link", replacement=item)
        for options in (dict(kind="comment"), dict(kind="correction", message=" \t"),
                        dict(kind="comment", message="a"*8193), dict(kind="comment", message="\x00"),
                        dict(kind="up", actor=" "), dict(kind="up", actor="Reader "),
                        dict(kind="bad_link", target="x"*2049), dict(kind="bad_link", target=None),
                        dict(kind="bad_link", replacement=ITEM), dict(kind="down", message="why"),
                        dict(kind="resolved", target=True), dict(kind="resolved", target="-1"),
                        dict(kind="resolved", target=2**63), dict(kind="unknown")):
            with self.subTest(kind=options["kind"]), self.assertRaises(ValueError):
                self.add(**options)
        for bad in (dict(limit=0), dict(limit=101), dict(limit=True), dict(offset=-1), dict(offset=2**63)):
            with self.assertRaises(ValueError):
                feedback.thread(self.db, ITEM, **bad)
            with self.assertRaises(ValueError):
                feedback.inbox(self.db, "Owner", **bad)
        self.assertEqual(feedback.summary(self.db, ITEM)["events"], 0)

    def test_old_readonly_schema_and_indexed_inbox(self):
        with closing(sqlite3.connect(":memory:")) as old:
            old.execute("PRAGMA query_only=ON")
            self.assertEqual(feedback.inbox(old, "Owner")["entries"], [])
            self.assertEqual(feedback.thread(old, ITEM)["entries"], [])
            self.assertEqual(feedback.summary(old, ITEM)["score"], 0)
            self.assertFalse(old.in_transaction)
        with closing(connect(self.path, readonly=True)) as reader:
            self.assertEqual(feedback.summary(reader, ITEM)["events"], 0)
            self.add("bad_link")
            sql = []
            reader.set_trace_callback(sql.append)
            page = feedback.inbox(reader, "Owner", offset=500)
            reader.set_trace_callback(None)
            self.assertEqual((page["entries"], page["count"]), ([], 1))
            query, = [s for s in sql if " AS resolved_by" in s]
            plan = list(reader.execute("EXPLAIN QUERY PLAN " + query))
            self.assertTrue(any("feedback_inbox" in row[-1] for row in plan))
            self.assertEqual(feedback.thread(reader, ITEM, limit=1)["count"], 1)

    def test_atomic_writes_and_history_guards(self):
        self.db.execute("BEGIN")
        self.add("up")
        self.assertTrue(self.db.in_transaction)
        self.assertEqual(feedback.summary(self.db, ITEM)["up"], 1)
        self.db.rollback()
        self.assertEqual(feedback.summary(self.db, ITEM)["events"], 0)
        issue = self.add("bad_link")["entry"]
        self.add("resolved", "Owner", target=issue["id"])
        for sql in ("DELETE FROM shared_feedback", "UPDATE shared_feedback SET kind='clear'",
                    "INSERT OR REPLACE INTO shared_feedback SELECT * FROM shared_feedback",
                    """INSERT OR REPLACE INTO shared_feedback
                       SELECT NULL,item,author,actor,voter,kind,message,target,replacement,created
                       FROM shared_feedback WHERE kind='resolved'"""):
            with self.subTest(sql=sql), self.assertRaisesRegex(sqlite3.IntegrityError, "append-only"):
                with self.db:
                    self.db.execute(sql)
        self.assertEqual(feedback.summary(self.db, ITEM)["events"], 2)

    def test_concurrent_voting_and_single_resolution(self):
        def race(actor, kinds, target=""):
            ready = Barrier(len(kinds))
            def run(kind):
                with closing(sqlite3.connect(self.path, timeout=5)) as db:
                    ready.wait(timeout=5)
                    try:
                        return feedback.record(db, item=ITEM, actor=actor, kind=kind, target=target)
                    except ValueError as exc:
                        self.assertIn("open issue", str(exc))
                        self.assertFalse(db.in_transaction)
                        return None
            with ThreadPoolExecutor(max_workers=len(kinds)) as pool:
                return list(filter(None, pool.map(run, kinds)))
        results = race("Reader", ["up", "down", "up", "down"])
        self.assertEqual(len(results), 4)
        last = max(results, key=lambda r:r["entry"]["id"])["entry"]["kind"]
        self.assertEqual(feedback.summary(self.db, ITEM)["score"], 1 if last == "up" else -1)
        issue = self.add("bad_link")["entry"]
        self.assertEqual(len(race("Owner", ["resolved", "resolved"], issue["id"])), 1)
        self.assertEqual(feedback.thread(self.db, ITEM)["count"], 6)


if __name__ == "__main__":
    unittest.main()
