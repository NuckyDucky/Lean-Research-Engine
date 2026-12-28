"""Exercise storage reuse through public search, publication and recovery in scratch."""
from pathlib import Path
import tempfile
import unittest

from engine import Engine, catalogue
from engine.bulk import Loader
from engine.store import digest, encode


def declaration(module="A", name="P.root", **changes):
    row = dict(module=module, name=name, status="loaded", kind="theorem", line=1,
               statement="BoundaryWitness", doc="RareDocToken", axioms=[],
               tree=["const", "BoundaryWitness", []],
               type_dependencies=["BoundaryWitness"], dependencies=["P.step"])
    row.update(changes)
    return row


class ReuseBoundaries(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.db = self.root / "data" / "research.db"
        self.engine = Engine(self.db)
        self.addCleanup(self.engine.close)

    def stage(self, generation, rows=None, *, label="loaded", group="main", sources=None,
              imports=("Base", "Extra"), bindings=None, plan=None, engine=None):
        rows = rows or [declaration()]
        modules = sorted({row["module"] for row in rows})
        folder = self.root / f"{label}-{generation}"
        folder.mkdir(exist_ok=True)
        config = dict(modules=modules, compiler="compiler", toolchain="4.37.0",
                      worker_sha256="a"*64, manifest_sha256="b"*64,
                      source_sha256={m:"c"*64 for m in modules},
                      object_sha256={m:"d"*64 for m in modules})
        config.update(plan or {})
        (folder / "plan.json").write_bytes(encode(config).encode())
        with (folder / "manifest.jsonl").open("wb") as manifest:
            for module in modules:
                name = module + ".jsonl"
                records = [encode(r) for r in rows if r["module"] == module]
                raw = ("\n".join(records) + "\n").encode()
                (folder / name).write_bytes(raw)
                entry = dict(file=name, module=module, imports=imports, count=len(records),
                             bytes=len(raw), compiler=config["compiler"], toolchain=config["toolchain"])
                manifest.write((encode(entry) + "\n").encode())
        if sources is None:
            sources = {m:m+".lean" for m in modules}
        pins = dict(import_groups={group:modules}, frozen=str(generation))
        if label.startswith("lib-"):
            pins["project"] = label[4:]
        loader = Loader((engine or self.engine).db, folder, label, sources, pins, bindings=bindings)
        self.assertTrue(loader.poll())
        return loader

    def test_links_follow_new_supplier_and_restore_keeps_shared_ids(self):
        first = self.stage(1, [declaration(), declaration("B", "P.step", dependencies=[])])
        old = first.publish()["revision"]
        reader = Engine(self.db, readonly=True)
        self.addCleanup(reader.close)

        def pair(engine):
            root, = engine.search("P.root", label="loaded", exact=True)
            step, = engine.search("P.root", label="loaded", mode="related")
            self.assertEqual((step["name"], step["links"]["relation"]), ("P.step", "supplies_seed"))
            return root["rev"], root["id"], step["id"]

        rev, root_id, old_step = pair(reader)
        self.assertEqual(rev, old)
        rows = [declaration(), declaration("B", "P.step", line=9, dependencies=[])]
        second = self.stage(2, rows)
        self.assertEqual(pair(reader), (old, root_id, old_step))

        def abort(db, revision):
            raise RuntimeError("abort publication")

        with self.assertRaisesRegex(RuntimeError, "abort publication"):
            second.publish(before_commit=abort)
        self.assertEqual(pair(reader), (old, root_id, old_step))
        result = second.publish()
        self.assertEqual(result["bodies_reused"], 1)
        self.assertEqual(result["declarations_reused"], 2)
        rev, current, new_step = pair(reader)
        self.assertEqual((rev, current), (result["revision"], root_id))
        self.assertNotEqual(rev, old)
        self.assertNotEqual(new_step, old_step)
        with self.assertRaises(ValueError):
            reader.get(old_step)
        # Check the revision from this exact run and row list.
        hashes = [(m, second.seen[m][2]) for m in sorted(second.seen)]
        self.assertEqual(rev, digest(encode([second.run, hashes]).encode()))
        vault, restored = self.root / "vault", self.root / "restored"
        catalogue.backup(self.db.parent, vault)
        catalogue.recover(vault, restored)
        recovered = Engine(restored / "research.db")
        self.addCleanup(recovered.close)
        self.assertEqual(pair(recovered), (rev, root_id, new_step))
        self.assertEqual(self.stage(3, rows, engine=recovered).publish()["bodies_reused"], 2)
        self.assertEqual(pair(recovered)[1:], (root_id, new_step))

    def test_cross_project_features_do_not_carry_source_or_axiom_evidence(self):
        self.stage(1).publish()
        old, = self.engine.search("P.root", label="loaded", exact=True)
        other = declaration("Other", line=23, axioms=["propext"])
        result = self.stage(2, [other], label="other", sources={},
                            plan={"source_sha256":{}, "object_sha256":{"Other":"f"*64}}).publish()
        self.assertEqual((result["bodies_reused"], result["declarations_reused"]), (0, 1))
        hit, = self.engine.search("RareDocToken", label="other", depends="P.step")
        self.assertNotEqual(hit["id"], old["id"])
        self.assertEqual(self.engine.search("P.root", label="other", axioms=[]), [])
        self.assertEqual(self.engine.get(old["id"])["extra"]["axioms"], [])
        full = self.engine.get(hit["id"])
        self.assertEqual((full["label"], full["line"], full["path"]), ("other", 23, "lean://Other"))
        self.assertEqual(full["extra"]["object_sha256"], "f"*64)
        self.assertTrue({"source_match", "source_sha256"}.isdisjoint(full["extra"]))
        tree_hit, = self.engine.tree(other["tree"], label="other")
        self.assertEqual(tree_hit["id"], hit["id"])
        self.assertEqual(self.engine.tree(["const", "BoundaryWitness", "_"], sub=True,
                                          label="other")[0]["id"], hit["id"])

    def test_fresh_features_when_one_input_changes(self):
        self.stage(1).publish()
        changes = [
            dict(name="P.renamed"), dict(kind="def"), dict(statement="NovelSignature"),
            dict(doc="NovelDocumentation"), dict(dependencies=["P.newStep"]),
            dict(type_dependencies=["BoundaryWitness", "P.extraSymbol"]),
            dict(tree=["const", "BoundaryWitness", [["param", 0]]]),
        ]
        for gen, changed in enumerate(changes, 2):
            with self.subTest(changed=changed):
                entry = declaration(**changed)
                report = self.stage(gen, [entry]).publish()
                self.assertEqual((report["declarations_reused"], report["declarations_indexed"]), (0, 1))
                query = changed.get("doc", changed.get("statement", entry["name"]))
                hit, = self.engine.search(query, label="loaded", depends=entry["dependencies"][0])
                full = self.engine.get(hit["id"])
                self.assertEqual(full["extra"]["type_dependencies"], entry["type_dependencies"])
                self.assertEqual(self.engine.tree(entry["tree"], label="loaded")[0]["id"], hit["id"])
                if "dependencies" in changed:
                    self.assertEqual(self.engine.search(query, label="loaded", depends="P.step"), [])

    def test_pin_boundaries_keep_distinct_ids(self):
        original = self.stage(1, bindings={"A":{"basis":"receipt"}})
        original.publish()
        old, = self.engine.search("P.root", label="loaded", exact=True)
        for gen, options in enumerate([
            dict(label="peer"), dict(group="isolated"), dict(imports=("Extra", "Base")),
            dict(sources={"A":"elsewhere.lean"}), dict(sources={}),
            dict(bindings={"A":{"basis":"object_only"}}),
            dict(plan={"source_sha256":{"A":"1"*64}}), dict(plan={"object_sha256":{"A":"2"*64}}),
            dict(plan={"parts_sha256":{"A":{"A.olean.private":"3"*64}}}),
            dict(plan={"manifest_sha256":"4"*64}), dict(plan={"worker_sha256":"5"*64}),
            dict(plan={"compiler":"other"}), dict(plan={"toolchain":"4.35.0"}),
        ], 2):
            with self.subTest(options=options):
                options.setdefault("bindings", {"A":{"basis":"receipt"}})
                trial = self.stage(gen, **options)
                self.assertEqual(trial.publish()["bodies_reused"], 0)
                hit, = self.engine.search("P.root", label=trial.label, exact=True)
                self.assertNotEqual(hit["id"], old["id"])

    def test_resume_must_reject_changed_path_or_binding_mode(self):
        self.stage(1).publish()
        for sources in ({"A":"different.lean"}, {}):
            with self.subTest(sources=sources), self.assertRaises(ValueError):
                self.stage(1, sources=sources)
        self.assertEqual(self.engine.search("P.root", label="loaded")[0]["path"], "A.lean")
