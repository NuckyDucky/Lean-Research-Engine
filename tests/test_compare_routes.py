"""Portable route comparisons use synthetic indexed records only."""
import unittest

from engine import Engine
from engine.protocol import dispatch


class CompareRoutes(unittest.TestCase):
    def setUp(self):
        self.engine = Engine(":memory:")
        self.addCleanup(self.engine.close)
        self.install("before")
        self.install("after")

    def install(self, label, *, partial=False, long=False, reverse=False):
        before = label == "before"
        one = label+".one"
        two = "β"*9000 if long else label+".two"
        records = [
            ("root", label, ["long", "short"]),
            ("long", "Example", ["middle"]),
            ("short", "Example", [one, two, "exit", "enter", "move", "same", label+".other"]),
            ("middle", "Example", [one, "move"]),
            (one, "Package.A", []), (two, "Package.A", []),
            ("exit", "Package.A" if before else "Other", []),
            ("enter", "Other" if before else "Package.B", []),
            ("move", "Package."+label, []), ("same", "Package.A", []),
            (label+".other", "Other", []),
        ]
        if partial:
            records.append(("move", "Different", ["hidden"]))
            records.remove(("same", "Package.A", []))
        if reverse:
            records.reverse()
        rows = [dict(name=name, module=module, dependencies=deps, type_dependencies=[], line=1,
                     kind="theorem", status="loaded", axioms=[], tree=["const","True",[]], statement="True")
                for name,module,deps in records]
        revision = label + ("-reordered" if reverse else "")
        self.engine.environment(dict(rows=rows, imports=["Example"], fingerprint=revision, toolchain="mock"), label)

    def compare(self, **options):
        args = dict(left="root", right="root", label="before", right_label="after", module_prefix="Package.")
        return dispatch(self.engine, "compare", dict(args, **options))

    def test_filter_does_not_convert_owner_changes_to_closure_changes(self):
        result = self.compare()
        self.assertEqual(result["only_left_dependencies"]["count"], 3)
        self.assertEqual(result["only_right_dependencies"]["count"], 3)
        routes = result["routes"]
        self.assertTrue(routes["complete"])
        self.assertFalse(routes["traversal_truncated"] or routes["output_truncated"])
        for side, label in (("left","before"), ("right","after")):
            identity = routes[side]
            self.assertEqual((identity["label"], identity["revision"], identity["module"]), (label,)*3)
            self.assertEqual(identity["id"], result[side]["id"])
            self.assertEqual((identity["matched"], identity["reached"]), (5,11))
            self.assertRegex(identity["observed_sha256"], r"^[a-f0-9]{64}$")
            self.assertEqual(identity["graph_source"], "indexed")
        self.assertEqual(routes["removed"]["count"], 2)
        self.assertEqual(routes["added"]["count"], 2)
        before = routes["removed"]["sample"][0]
        self.assertEqual(before["left_path"], ["root", "short", "before.one"])
        self.assertIsNone(before["right_path"])
        self.assertEqual(routes["added"]["sample"][0]["right_path"], ["root","short","after.one"])
        changes = routes["reassigned"]
        self.assertEqual((changes["count"],changes["entered_filter"],changes["left_filter"]), (3,1,1))
        self.assertEqual([x["name"] for x in changes["sample"]], ["enter", "exit", "move"])
        move = changes["sample"][-1]
        self.assertEqual((move["left_owner"], move["right_owner"]), ("Package.before","Package.after"))
        self.assertEqual(move["left_path"], ["root","short","move"])
        self.assertEqual(move["left_path"], move["right_path"])

    def test_unfiltered_comparison_and_digest_stability(self):
        def both():
            return dispatch(self.engine, "compare", dict(left="root", right="root", label="before",
                                                         right_label="after"))["routes"]
        initial = both()
        self.assertEqual(initial["reassigned"]["count"], 4)
        self.assertEqual(initial["added"]["count"], 3)
        self.assertEqual(initial["right"]["matched"], 11)
        self.install("after", reverse=True)
        self.assertEqual(initial["right"]["observed_sha256"], both()["right"]["observed_sha256"])
        self.assertNotEqual(initial["right"]["observed_sha256"], initial["left"]["observed_sha256"])

    def test_missing_or_duplicate_rows_keep_owner_unknown(self):
        self.install("partial", partial=True)
        result = self.compare(right_label="partial")
        routes = result["routes"]
        self.assertFalse(result["both_graphs_complete"] or routes["complete"])
        self.assertEqual(routes["right"]["missing_count"], 2)
        self.assertEqual(routes["right"]["unowned"], 2)
        self.assertEqual(routes["reassigned"]["count"], 2)
        self.assertNotIn("move", [x["name"] for x in routes["reassigned"]["sample"]])
        for bounds in (dict(max_nodes=2), dict(depth=1)):
            short = self.compare(**bounds)["routes"]
            self.assertTrue(short["traversal_truncated"])
            self.assertFalse(short["complete"])

    def test_whole_path_previews_and_invalid_filter(self):
        small = self.compare(limit=1)["routes"]
        self.assertTrue(small["output_truncated"] and small["complete"])
        self.assertEqual(small["reassigned"]["count"], 3)
        self.assertEqual(len(small["reassigned"]["sample"]), 1)
        self.install("longer", long=True)
        added = self.compare(right_label="longer")["routes"]["added"]
        self.assertTrue(added["output_truncated"])
        self.assertEqual(added["count"], 2)
        self.assertEqual([w["name"] for w in added["sample"]], ["longer.one"])
        for prefix in (" ", "M"*251):
            with self.assertRaisesRegex(ValueError,"module_prefix"):
                self.compare(module_prefix=prefix)
