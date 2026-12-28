import os
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch
import zlib

from engine import catalogue as cat, autobackup as auto
from engine.store import connect, snapshot


class CatalogueTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        root = Path(work.name)
        self.data = root / "catalogue"
        self.vault = root / "private"
        self.target = root / "recovered"
        self.db = connect(self.data / "research.db")
        self.addCleanup(self.db.close)
        self.commit("v1")
        self.file = self.data / "objects" / "α.olean"
        self.file.parent.mkdir()
        self.file.write_bytes(b"x" * (cat.BLOCK+27))
        self.peer = self.data / "copy"
        self.peer.write_bytes(self.file.read_bytes())
        os.link(self.file, self.data / "alias")
        os.link(self.file, root / "outside")
        self.extra = root / "evidence"
        self.extra.write_bytes(b"external")
        (self.data / "projects").mkdir()
        (self.data / "projects/enabled").touch()

    def commit(self, revision):
        snapshot(self.db, "example", "", rev=revision)
        self.db.commit()

    def backup(self):
        return cat.backup(self.data, self.vault, [self.extra])

    def test_wal_and_aliases(self):
        self.db.execute("UPDATE snapshot SET rev='uncommitted'")
        result = self.backup()
        self.assertEqual(result["hardlinks"], 1)
        self.assertEqual(cat.recover(self.vault)["snapshot"], 1)
        restored = cat.recover(self.vault, self.target)
        self.assertEqual(restored["readback_paths"], result["paths"])
        self.assertEqual(restored["databases_checked"], 1)
        self.assertFalse((self.target/"projects/enabled").exists())
        self.assertEqual((self.target/"external-evidence/0000-evidence").read_bytes(), b"external")
        alias = self.target / "alias"
        self.assertTrue(alias.samefile(self.target / "objects/α.olean"))
        self.assertFalse(alias.samefile(self.file))
        self.assertFalse(alias.samefile(self.target/"copy"))
        self.assertEqual(alias.stat().st_nlink, 2)
        db = cat.readonly(self.target/"research.db")
        try:
            self.assertEqual(db.execute("SELECT rev FROM snapshot").fetchone()[0], "v1")
        finally:
            db.close()

    def test_incremental_and_history(self):
        self.backup()
        self.assertEqual(self.backup()["new_stored_bytes"], 0)
        self.commit("v2")
        self.peer.write_bytes(b"other")
        changed = self.backup()
        self.assertGreater(changed["cached_files"], 0)
        self.assertGreater(changed["new_stored_bytes"], 0)
        cat.recover(self.vault, self.target, 1)
        self.assertEqual((self.target/"copy").read_bytes(), self.file.read_bytes())
        other = self.target.with_name("other")
        cat.recover(self.vault, other)
        self.assertEqual((other/"copy").read_bytes(), b"other")
        with self.assertRaises(FileExistsError):
            cat.recover(self.vault, other)

    def test_export_staging_is_excluded(self):
        parent = self.data / "projects/exports/pin"
        temp = parent / ".project-work"
        temp.mkdir(parents=True)
        (temp/"config.json").write_bytes(b"pending")
        (parent/"published.json").write_bytes(b"stable")
        self.backup()
        cat.recover(self.vault, self.target)
        restored = self.target / parent.relative_to(self.data)
        self.assertEqual([p.name for p in restored.iterdir()], ["published.json"])

    def test_unsafe_paths(self):
        for name in ("", "..", "../x", "/a", "b\\c", "C:/x", "file:stream", "a//b", "name."):
            with self.subTest(name=name), self.assertRaises(ValueError):
                cat.safe(name)
        with self.assertRaises(ValueError):
            cat.backup(self.data, self.data / "vault")

    def mutate(self, sql, args=()):
        with cat.closing(sqlite3.connect(self.vault/cat.VAULT)) as db:
            db.execute(sql, args)
            db.commit()

    def test_corrupt_block_aborts_restore(self):
        self.backup()
        self.mutate("UPDATE blocks SET codec=0,body=x'00'")
        with self.assertRaises(ValueError):
            cat.recover(self.vault, self.target)
        self.assertFalse(self.target.exists())
        cat.backup(self.data, self.vault, [self.extra], full=True)
        self.assertEqual(cat.recover(self.vault, number=1)["snapshot"], 1)

    def test_rebackup_included_evidence(self):
        self.backup()
        cat.recover(self.vault, self.target)
        self.extra.write_bytes(b"later")
        cat.backup(self.target, self.vault, [self.extra])
        other = self.target.with_name("recovered-twice")
        cat.recover(self.vault, other)
        self.assertEqual({p.read_bytes() for p in (other/"external-evidence").iterdir()},
                         {b"external", b"later"})

    def test_unsupported_nested_wal(self):
        path = self.data / "objects/cache.sqlite"
        with cat.closing(sqlite3.connect(path)) as db:
            db.execute("PRAGMA journal_mode=WAL")
            db.execute("CREATE TABLE example(n INTEGER)")
            with self.assertRaisesRegex(ValueError, "Active external database"):
                self.backup()

    def test_forged_manifest(self):
        self.backup()
        with cat.closing(cat.readonly(self.vault/cat.VAULT)) as db:
            _, obj = cat.latest(db)
        obj["files"][0][1][0] = "../write"
        packed = zlib.compress(cat.encode(obj))
        self.mutate("UPDATE snapshots SET digest=?,body=?", (cat.sha(packed), packed))
        with self.assertRaises(ValueError):
            cat.recover(self.vault, self.target)
        self.assertFalse(self.target.exists())

    def test_lock_and_interrupted_copy(self):
        self.backup()
        with cat.lock(self.vault/"writer.lock"), self.assertRaises(BlockingIOError):
            self.backup()
        self.commit("v2")
        with patch.object(cat, "pack", side_effect=OSError("disk full")), self.assertRaises(OSError):
            self.backup()
        self.assertEqual(cat.recover(self.vault)["snapshot"], 1)

    def test_watch_revision_lifecycle(self):
        cfg = dict(vault=str(self.vault), include=[], minimum=0, interval=1)
        path = auto.settings(self.data)
        path.parent.mkdir()
        auto.save(path, cfg)
        first = auto.run(self.data, True)
        self.assertEqual(first["snapshot"], 1)
        self.assertEqual(auto.run(self.data, True)["snapshot"], 1)
        self.commit("v2")
        self.assertEqual(auto.tick(self.data, dict(cfg, minimum=100))["state"], "pending")
        self.assertEqual(auto.run(self.data, True)["snapshot"], 2)
        path.unlink()
        self.assertEqual(auto.run(self.data)["state"], "disabled")

    def test_catalogue_cli(self):
        args = ["--data", str(self.data), "--vault", str(self.vault)]
        self.assertEqual(cat.main(args+["backup"]), 0)
        self.assertEqual(cat.main(args+["list"]), 0)
        self.assertEqual(cat.main(args+["info", "--snapshot", "1", "--evidence"]), 0)
        self.assertEqual(cat.main(args+["restore", str(self.target)]), 0)
        self.assertEqual(cat.main(args+["restore", str(self.target)]), 1)
