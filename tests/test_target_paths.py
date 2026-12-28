"""Last-hop audit witnesses in synthetic, portable loaded environments."""
import unittest

from engine import Engine
from engine.protocol import dispatch
from engine.store import encode


def row(name, deps=(), types=(), owner="Example"):
    result = dict(name=name, module=owner, kind="theorem", statement="True", line=1,
                  status="loaded", tree=["const", "True", []], axioms=[], dependencies=deps)
    if types is not None:
        result["type_dependencies"] = types
    return result


class TargetPaths(unittest.TestCase):
    def setUp(self):
        self.engine = Engine(":memory:")
        self.addCleanup(self.engine.close)
        self.load([
            row("root", ["goal", "step", "via"]),
            row("goal", ["goal", "cycle", "alternate"]),
            row("step", ["goal"], ["goal"]),
            row("via", ["alternate"]),
            row("cycle", ["goal"]),
            row("alternate", ["goal"], None, "Imported"),
            row("unrelated", ["goal"]),
        ])

    def load(self, rows, label="demo"):
        self.engine.environment(dict(rows=rows, fingerprint=label, imports=["Example"],
                                     toolchain="fixture"), label)

    def audit(self, **options):
        args = dict(ident="root", label="demo", scope="full", require=["goal"],
                    forbid=["unrelated", "missing"])
        return dispatch(self.engine, "audit", dict(args, **options))

    def test_shortest_simple_detour_and_distinct_last_edges(self):
        result = self.audit()
        self.assertTrue(result["graph_complete"])
        self.assertEqual(result["required_paths"]["goal"], ["root", "goal"])
        self.assertEqual(result["forbidden_status"], "absent_in_graph")
        info = result["target_paths"]
        self.assertFalse(info["output_truncated"] or info["traversal_truncated"])
        items = info["targets"]
        self.assertEqual(info["target_count"], 3)
        self.assertTrue(items["unrelated"]["in_graph"])
        self.assertFalse(items["unrelated"]["reachable"] or items["missing"]["in_graph"])
        target = items["goal"]
        self.assertEqual((target["incoming_count"], target["circular_count"]), (5, 2))
        incoming = {entry["parent"]:entry for entry in target["incoming"]}
        self.assertEqual(incoming["alternate"]["path"], ["root", "via", "alternate", "goal"])
        self.assertEqual(incoming["alternate"]["owner"], "Imported")
        self.assertEqual({p:r["edge"] for p,r in incoming.items()},
                         dict(root="value_only", step="type", alternate="unknown"))

    def test_missing_and_ambiguous_names_are_not_resolved_from_another_snapshot(self):
        self.load([row("root", ["step", "goal", "empty"]), row("step", ["goal"]),
                   row("step", ["unrelated"], owner="Other"), row("empty", None)], "partial")
        result = self.audit(label="partial", require=["step", "goal", "empty"])
        self.assertFalse(result["graph_complete"])
        self.assertFalse(result["target_paths"]["complete"])
        self.assertFalse(result["target_paths"]["traversal_truncated"])
        self.assertEqual(result["missing_count"], 3)
        self.assertEqual(result["forbidden_status"], "unknown")
        targets = result["target_paths"]["targets"]
        self.assertEqual(targets["step"]["resolution"], "ambiguous")
        self.assertIsNone(targets["step"]["owner"])
        self.assertIsNone(targets["step"]["in_graph"])
        self.assertTrue(targets["goal"]["reachable"])
        self.assertFalse(targets["goal"]["in_graph"])
        self.assertEqual(targets["goal"]["resolution"], "missing")
        self.assertEqual(targets["empty"]["resolution"], "missing_dependencies")
        self.assertIsNone(targets["unrelated"]["reachable"])

    def test_group_boundary_and_inconsistent_types(self):
        self.load([row("root", ["step"]), row("step", ["goal"], ["wrong"]),
                   row("goal", ["hidden"], owner="Other")], "groups")
        groups = {"local":["Example"], "separate":["Other"]}
        with self.engine.db as db:
            db.execute("UPDATE snapshot SET meta=json_set(meta,'$.pins',json(?)) WHERE label='groups'",
                       (encode(dict(import_groups=groups)),))
        result = self.audit(label="groups", forbid=["hidden"])
        self.assertFalse(result["graph_complete"])
        self.assertEqual(result["forbidden_paths"], {})
        item = result["target_paths"]["targets"]["goal"]
        self.assertEqual(item["resolution"], "outside_group")
        self.assertEqual(item["incoming"][0]["edge"], "unknown")

    def test_output_and_walk_bounds_are_distinct(self):
        partial = self.audit(max_nodes=2)["target_paths"]
        self.assertTrue(partial["traversal_truncated"])
        self.assertIsNone(partial["targets"]["unrelated"]["reachable"])
        preview = self.audit(limit=1)["target_paths"]
        self.assertTrue(preview["output_truncated"])
        self.assertFalse(preview["traversal_truncated"])
        self.assertEqual(preview["targets"]["goal"]["incoming_count"], 5)
        self.assertEqual(len(preview["targets"]["goal"]["incoming"]), 1)
        shallow = self.audit(depth=2)
        self.assertTrue(shallow["graph_complete"])
        self.assertTrue(shallow["target_paths"]["targets"]["goal"]["traversal_truncated"])
        oversized = self.audit(forbid=["α"*9000])["target_paths"]
        self.assertTrue(oversized["output_truncated"])
        self.assertEqual(set(oversized["targets"]), {"goal"})
        self.assertNotIn("target_paths", self.audit(require=[], forbid=[]))
