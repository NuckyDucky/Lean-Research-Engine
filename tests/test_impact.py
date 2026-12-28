"""Replacement-graph counterfactuals run against synthetic evidence only."""
import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zlib

from engine import impact
from engine.store import checkpoint, connect, digest, encode


RAW = (
    "Root\troot\ttrue\tfalse\t1,2,3\t1\n"
    "A\touter\ttrue\tfalse\t4,5,6,7\t4,5\n"
    "Tactic\tbypass\ttrue\tfalse\t7\t\n"
    "T.Hidden\tresident\ttrue\tfalse\t8\t\n"
    "T.O\ttype\tfalse\tfalse\t9\t\n"
    "T.Flow\tinner\ttrue\tfalse\t10,11\t10\n"
    "T.Body\tlost\ttrue\tfalse\t\t\n"
    "T.Bypass\tshared\ttrue\tfalse\t\t\n"
    "T.Hidden\tignored\ttrue\tfalse\t\t\n"
    "T.O\tnested\tfalse\tfalse\t\t\n"
    "T.Q\tinterface\tfalse\tfalse\t\t\n"
    "T.Body\tinnerProof\ttrue\tfalse\t\t\n"
).encode()


class Impact(unittest.TestCase):
    def setUp(self):
        self.graph = impact._Replay(RAW, b"resident\n")

    def analyze(self, suppliers, types=None, root="root"):
        g = self.graph
        return impact.analyze(root, suppliers, "T.", g.owner, g.dependencies,
                              types or g.types, residents=g.residents)

    def test_alternate_paths_residents_and_recursive_type_edges(self):
        result = self.analyze(["outer", "inner"])
        self.assertEqual(result["baseline"], dict(reachable=10, prefix_names=7, prefix_modules=5))
        self.assertTrue(result["exhaustive"])
        self.assertEqual(len(result["subsets"]), 4)
        outer = result["subsets"][1]
        self.assertEqual(outer["removed_sample"], ["lost"])
        self.assertEqual(outer["stop_at_name"]["prefix_names"], 1)  # shared via bypass
        self.assertEqual(outer["restored_by_types"], 5)
        self.assertEqual(outer["retaining_types"]["prefix_names"], 6)
        both = result["combined"]
        self.assertEqual(both["active_suppliers"], ["outer", "inner"])
        self.assertEqual(both["removed_sample"], ["innerProof", "lost"])
        self.assertEqual(both["retaining_types"]["reachable"], 8)
        self.assertEqual(both["removed_prefix_names"], 2)
        self.assertEqual(result["type_evidence"]["outer"]["beneath"]["prefix_names"], 7)
        self.assertEqual(both["active_hypotheses"], 2)
        self.assertEqual(both["shadowed_suppliers"], [])
        self.assertEqual(both["not_reached_suppliers"], [])
        paths = both["surviving_paths"]
        self.assertEqual(paths["via_type"]["path"], ["root", "outer", "type"])
        self.assertEqual(paths["via_type"]["type_edges"], [1])
        self.assertTrue(paths["via_type"]["restored_by_types"])
        self.assertEqual(paths["bypass"]["path"], ["root", "bypass", "shared"])
        self.assertEqual(paths["bypass"]["type_edges"], [])
        self.assertEqual(paths["bypass"]["distance"], 2)
        self.assertIsNone(result["subsets"][0]["surviving_paths"]["via_type"])

    def test_shadowed_absent_and_active_cuts_have_different_meanings(self):
        result = self.analyze(["lost", "ignored", "outer", "inner"])
        row = result["combined"]
        self.assertEqual(row["active_suppliers"], ["outer", "inner"])
        self.assertEqual(row["shadowed_suppliers"], ["lost"])
        self.assertEqual(row["not_reached_suppliers"], ["ignored"])
        self.assertFalse(row["nonredundant"])
        self.assertEqual([(r["active_hypotheses"], r["remaining_prefix_names"])
                          for r in result["cost_ranking"]], [(1, 6), (1, 6), (2, 5)])
        pair = result["cost_ranking"][-1]
        self.assertEqual(pair["suppliers"], ["outer", "inner"])
        self.assertEqual(pair["remaining_reachable"], 8)

    def test_both_path_classes_may_reach_the_same_name(self):
        self.graph = impact._Replay(RAW.replace(b"4,5,6,7\t4,5", b"4,5,6,7\t7"), b"resident\n")
        row = self.analyze(["outer"])["combined"]
        paths = row["surviving_paths"]
        self.assertEqual(paths["via_type"]["path"], ["root", "outer", "shared"])
        self.assertEqual(paths["bypass"]["path"], ["root", "bypass", "shared"])
        self.assertFalse(paths["via_type"]["restored_by_types"])
        self.assertEqual(row["retaining_types"]["prefix_names"], 1)
        self.assertEqual(row["restored_prefix_names"], 0)

    def test_nested_type_paths_and_active_but_redundant_cut(self):
        g = self.graph
        result = impact.analyze("root", ["outer", "inner"], "T.Q", g.owner, g.dependencies,
                                g.types, residents=g.residents)
        row = result["combined"]
        self.assertEqual(row["active_hypotheses"], 2)
        self.assertFalse(row["nonredundant"])
        self.assertEqual(result["cost_ranking"], [])
        paths = row["surviving_paths"]
        self.assertIsNone(paths["bypass"])
        self.assertEqual(paths["via_type"]["path"], ["root", "outer", "inner", "interface"])
        self.assertEqual(paths["via_type"]["type_edges"], [1, 2])

    def test_joint_reduction_needs_both_aliases(self):
        edges = {"r": ["x", "y"], "x": ["z"], "y": ["z"], "z": ["z"]}
        result = impact.analyze("r", ["x", "y"], "z", str, edges.get, lambda n: [])
        self.assertTrue(result["combined"]["nonredundant"])
        self.assertEqual(result["cost_ranking"], [
            dict(suppliers=["x", "y"], active_hypotheses=2, remaining_prefix_names=0,
                 remaining_reachable=3)])
        self.assertEqual(result["combined"]["surviving_paths"], dict(via_type=None, bypass=None))

    def test_long_witness_has_an_explicit_gap(self):
        edges = {str(i): [str(i+1)] for i in range(40)}
        edges["40"] = []
        result = impact.analyze("0", ["3"], "40", str, edges.get, edges.get)
        sample = result["combined"]["surviving_paths"]["via_type"]
        self.assertTrue(sample["truncated"])
        self.assertEqual((sample["distance"], sample["type_edges"]), (40, [3]))
        self.assertEqual(sample["path"][16], None)
        self.assertEqual((sample["path"][0], sample["path"][-1]), ("0", "40"))

    def test_unknown_and_inconsistent_type_evidence(self):
        result = self.analyze(["outer"], lambda name: None)
        self.assertEqual(result["combined"]["status"], "unknown")
        self.assertIsNone(result["combined"]["retaining_types"])
        self.assertIsNone(result["combined"]["removed_prefix_names"])
        self.assertIsNone(result["combined"]["surviving_paths"])
        self.assertIsNone(result["combined"]["shadowed_suppliers"])
        self.assertEqual(result["cost_ranking"], [])
        # Missing type evidence for an unreachable inner cut changes nothing.
        shadowed = self.analyze(["outer", "lost"], lambda n: self.graph.types(n) if n == "outer" else None)
        self.assertEqual(shadowed["combined"]["shadowed_suppliers"], ["lost"])
        self.assertEqual(shadowed["combined"]["status"], "computed")
        self.assertEqual(self.analyze(["type"])["combined"]["status"], "unknown")
        with self.assertRaisesRegex(ValueError, "outside"):
            self.analyze(["outer"], lambda name: ["ignored"])

    def test_no_credit_for_an_unreachable_supplier(self):
        result = self.analyze(["ignored", "outer"])
        self.assertEqual(result["type_evidence"]["ignored"]["status"], "not_reached")
        self.assertEqual(result["ranking"][0]["suppliers"], ["outer"])
        self.assertEqual(result["ranking"][1]["reduction"], 0)

    def test_cycle_and_subset_bound(self):
        self.graph = impact._Replay(RAW.replace(b"9\t\n", b"9,0\t\n"), b"resident\n")
        self.assertEqual(self.analyze(["outer"])["baseline"]["reachable"], 10)
        self.assertEqual(len(self.analyze(["root", "outer", "inner", "shared", "lost"])["subsets"]), 32)
        many = self.analyze(["root", "outer", "inner", "shared", "lost", "bypass"])
        self.assertFalse(many["exhaustive"])
        self.assertEqual(len(many["ranking"]), 6)
        self.assertEqual(many["subsets"], [])

    def test_invalid_queries_and_graph(self):
        for bad in [[], ["inner", "inner"], ["\tinjected"], [str(n) for n in range(17)]]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.analyze(bad)
        with self.assertRaisesRegex(ValueError, "resident"):
            self.analyze(["inner"], root="resident")
        with self.assertRaisesRegex(ValueError, "resident"):
            impact._Replay(RAW, b"not-present\n")
        with self.assertRaisesRegex(ValueError, "row"):
            impact._Replay(RAW + RAW, b"")
        for bad in (b"-1", b"12"):
            with self.subTest(edge=bad), self.assertRaisesRegex(ValueError, "edge"):
                impact._Replay(RAW.replace(b"1,2,3", bad), b"").dependencies("root")
