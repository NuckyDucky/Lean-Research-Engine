"""Synthetic catalogues only. No Lean worker is involved."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import sqlite3
import tempfile
from threading import Barrier
import unittest

from engine import catalogue, name_log
from engine.store import connect


NAME = "Example.α₁.lemma'"
REF = "leanref-" + "a"*64
ALT = "leanref-" + "b"*64


def append(db, expected="new", **overrides):
    fields = dict(name=NAME, ref=REF, action="propose", actor="local owner",
                  reason="Same statement in this environment", expected=expected)
    fields.update(overrides)
    return name_log.record(db, **fields)


class NamingLog(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.path = self.root / "data" / "research.db"
        self.db = connect(self.path)
        self.addCleanup(self.db.close)

    def test_older_readonly_catalogue_and_first_cas(self):
        with closing(connect(self.path, readonly=True)) as reader:
            before = reader.execute("PRAGMA schema_version").fetchone()[0]
            self.assertEqual(name_log.verify(reader, NAME),
                             dict(name=NAME, head="new", count=0, current=None, ok=True))
            self.assertEqual(name_log.history(reader, NAME)["entries"], [])
            self.assertEqual(name_log.history(reader, "_private.Foo.0.foo")["entries"], [])
            with self.assertRaisesRegex(ValueError, "Stale"):
                append(self.db, "0"*64)
            self.assertEqual(reader.execute("PRAGMA schema_version").fetchone()[0], before)
            first = append(self.db)
            self.assertEqual(name_log.history(reader, NAME)["entries"], [first["entry"]])
            with self.assertRaisesRegex(ValueError, "Stale"):
                append(self.db)  # Exact retry against 'new' must not duplicate the proposal.
            self.assertEqual(name_log.verify(reader, NAME)["count"], 1)
            self.assertFalse(reader.in_transaction)

    def test_transitions_paging_and_distinct_names(self):
        one = append(self.db, action="draft", ref="")
        self.assertIsNone(one["current"])
        two = append(self.db, one["head"], action="preferred")
        three = append(self.db, two["head"], ref=ALT)
        self.assertEqual(three["current"], two["entry"])
        page = name_log.history(self.db, NAME, limit=1)
        self.assertEqual(page["current"], two["entry"])
        self.assertEqual(page["entries"], [three["entry"]])
        four = append(self.db, three["head"], action="alias", ref=ALT)
        self.assertEqual(four["current"]["ref"], ALT)
        five = append(self.db, four["head"], action="retired", ref=ALT)
        self.assertEqual(name_log.verify(self.db, NAME)["current"], five["entry"])
        six = append(self.db, five["head"], action="reopen", ref="")
        seven = append(self.db, six["head"])
        self.assertIsNone(seven["current"])
        page = name_log.history(self.db, NAME, limit=2, offset=3)
        self.assertIsNone(page["current"])
        self.assertEqual(page["entries"], [four["entry"], three["entry"]])
        self.assertEqual((page["count"], page["head"]), (7, seven["head"]))
        self.assertEqual(name_log.history(self.db, NAME, offset=7)["entries"], [])
        previous = "new"
        for n, event in enumerate(reversed(name_log.history(self.db, NAME)["entries"]), 1):
            self.assertEqual(event["seq"], n)
            self.assertRegex(event["hash"], r"^[0-9a-f]{64}$")
            self.assertRegex(event["utc"], r"T\d\d:\d\d:\d\d\.\d{6}Z$")
            self.assertEqual(event["previous"], previous)
            previous = event["hash"]
        other = append(self.db, name="Other.«quoted.name»", action="preferred")
        self.assertEqual(other["count"], 1)
        self.assertEqual(name_log.verify(self.db, NAME)["head"], seven["head"])

    def test_invalid_inputs_are_rejected_before_write(self):
        for invalid in (
            dict(name=""), dict(name="A..x"), dict(name="A.x\n"), dict(name="x; DROP TABLE decl"),
            dict(ref=""), dict(ref=REF.upper()), dict(ref=None), dict(ref=REF+"0"),
            dict(action="publish"), dict(actor=" "), dict(reason=""), dict(actor="\x00"),
            dict(reason="x"*8193), dict(expected=""), dict(expected=None), dict(expected="x"*64),
        ):
            with self.subTest(invalid=list(invalid)), self.assertRaises(ValueError):
                append(self.db, **invalid)
        for paging in (dict(limit=0), dict(limit=True), dict(limit=101), dict(offset=-1)):
            with self.subTest(paging=paging), self.assertRaises(ValueError):
                name_log.history(self.db, NAME, **paging)
        self.assertEqual(name_log.verify(self.db, NAME)["count"], 0)

    def test_simultaneous_writers_cannot_both_advance_one_head(self):
        def race(prior):
            barrier = Barrier(2)
            def run(actor):
                with closing(sqlite3.connect(self.path, timeout=5)) as db:
                    barrier.wait(timeout=5)
                    try:
                        return append(db, prior, actor=actor)["head"]
                    except ValueError as exc:
                        self.assertIn("Stale", str(exc))
                        self.assertFalse(db.in_transaction)
                        return None
            with ThreadPoolExecutor(max_workers=2) as pool:
                winners = list(filter(None, pool.map(run, ("first", "second"))))
            self.assertEqual(len(winners), 1)
            self.assertEqual(name_log.verify(self.db, NAME)["head"], winners[0])
            return winners[0]
        race(race("new"))
        self.assertEqual(name_log.verify(self.db, NAME)["count"], 2)

    def test_failed_head_write_and_outer_rollback(self):
        first = append(self.db)
        self.db.execute("""CREATE TRIGGER test_failure BEFORE UPDATE ON name_head
                         BEGIN SELECT RAISE(ABORT,'injected failure'); END""")
        with self.assertRaisesRegex(sqlite3.IntegrityError, "injected"):
            append(self.db, first["head"], action="preferred")
        self.assertFalse(self.db.in_transaction)
        self.assertEqual(name_log.history(self.db, NAME)["entries"], [first["entry"]])
        self.db.execute("DROP TRIGGER test_failure")
        self.db.execute("BEGIN")
        second = append(self.db, first["head"], action="preferred")
        with self.assertRaisesRegex(ValueError, "Stale"):
            append(self.db, first["head"], action="alias")
        self.assertEqual(name_log.verify(self.db, NAME)["head"], second["head"])
        with closing(connect(self.path, readonly=True)) as reader:
            self.assertEqual(name_log.verify(reader, NAME)["head"], first["head"])
        self.db.rollback()
        self.assertEqual(name_log.verify(self.db, NAME)["head"], first["head"])

    def test_mutation_guards_and_verification_outside_requested_page(self):
        first = append(self.db)
        second = append(self.db, first["head"], action="preferred")
        for sql in ("UPDATE name_log SET reason='changed'", "DELETE FROM name_log",
                    "INSERT OR REPLACE INTO name_log SELECT * FROM name_log"):
            with self.subTest(sql=sql), self.assertRaisesRegex(sqlite3.IntegrityError, "append-only"):
                with self.db:
                    self.db.execute(sql)
        with self.db:
            self.db.execute("DROP TRIGGER name_log_no_update")
            self.db.execute("UPDATE name_log SET actor='changed' WHERE seq=1")
        with self.assertRaisesRegex(ValueError, "history"):
            name_log.history(self.db, NAME, limit=1)
        with self.assertRaisesRegex(ValueError, "history"):
            name_log.verify(self.db, NAME)
        with self.assertRaisesRegex(ValueError, "history"):
            append(self.db, second["head"])

    def test_truncated_tail_is_detected(self):
        first = append(self.db)
        append(self.db, first["head"])
        with self.db:
            self.db.execute("DROP TRIGGER name_log_no_delete")
            self.db.execute("DELETE FROM name_log WHERE seq=2")
        with self.assertRaisesRegex(ValueError, "history"):
            name_log.verify(self.db, NAME)

    def test_ignored_event_or_initial_head_never_publishes_half_a_write(self):
        first = append(self.db)
        for table in ("name_log", "name_head"):
            self.db.execute(f"""CREATE TRIGGER test_skip BEFORE INSERT ON {table}
                             BEGIN SELECT RAISE(IGNORE); END""")
            with self.assertRaises(ValueError):
                append(self.db, name="Another.name")
            self.assertEqual(name_log.verify(self.db, "Another.name")["count"], 0)
            self.db.execute("DROP TRIGGER test_skip")
        self.assertEqual(name_log.verify(self.db, NAME)["head"], first["head"])

    def test_catalogue_backup_keeps_chain_and_guards(self):
        first = append(self.db)
        second = append(self.db, first["head"], action="preferred")
        vault, target = self.root / "vault", self.root / "restored"
        catalogue.backup(self.path.parent, vault)
        append(self.db, second["head"], action="retired")
        catalogue.recover(vault, target)
        with closing(sqlite3.connect(target / "research.db")) as db:
            self.assertEqual(name_log.verify(db, NAME)["current"], second["entry"])
            with self.assertRaisesRegex(sqlite3.IntegrityError, "append-only"):
                with db:
                    db.execute("DELETE FROM name_log")
            self.assertEqual(append(db, second["head"])["count"], 3)


if __name__ == "__main__":
    unittest.main()
