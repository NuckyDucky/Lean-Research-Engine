"""Synthetic worker exports only. No Lean jobs or shared catalogue writes."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from engine import Engine, target_queue as queue
from engine.protocol import dispatch
from engine.targets import plan


def row(name, shape, *deps, typed=(), mod="Demo"):
    return dict(name=name, module=mod, line=1, kind="theorem", tree=["const",shape,[]],
                statement=shape, status="loaded", axioms=[], dependencies=list(deps),
                type_dependencies=list(typed))


def sample():
    return [row("A.top","Goal","A.step","Shared","SharedType",typed=["SharedType"]),
            row("B.top","Goal","B.step","Shared","SharedType",typed=["SharedType"]),
            row("A.step","Intermediate","A.input","External"),
            row("B.step","Intermediate","B.input","External"),
            row("A.input","Left"),row("B.input","Right"),row("Shared","Common"),
            row("SharedType","CommonType")]


class Assignments(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"research.db"
        self.e = Engine(self.path)
        self.addCleanup(self.e.close)
        self.put(sample())

    def put(self, rows, stamp="a", label="demo", compiler="mock"):
        self.e.environment(dict(rows=rows,imports=["Demo"],toolchain=compiler,
                                fingerprint=stamp*64),label)

    def preview(self, **kw):
        return plan(self.e,"A.top",label="demo",**kw)

    def test_divergence_and_overlap(self):
        result = self.preview()
        self.assertEqual([r["name"] for r in result["roots"]],["A.top","B.top"])
        self.assertEqual(result,self.preview())
        first,second = result["tasks"][:2]
        self.assertEqual(first["names"],["A.step","B.step"])
        self.assertEqual(first["witnesses"][1]["path"],["B.top","B.step"])
        self.assertEqual(first["proof_dependencies"]["shared_count"],1)
        self.assertEqual(second["names"],["Shared"])
        self.assertEqual([dispatch(self.e,c["tool"],c["arguments"])["name"]
                          for c in first["inspect"]],["A.step","B.step","A.input","B.input"])
        self.assertTrue(dispatch(self.e,"compare",first["check"]["arguments"]))
        for c in second["checks"]:
            self.assertTrue(dispatch(self.e,c["tool"],c["arguments"]))
        self.assertFalse(queue.history(self.e.db)["events"])

    def test_focus_and_boundary(self):
        r = self.preview(focus=["SharedType","External","Nothing"])
        self.assertEqual(r["tasks"][0]["witnesses"][0]["edge"],"type")
        self.assertEqual(r["tasks"][1]["witnesses"][0]["resolution"],"outside_export")
        self.assertEqual(r["focus_unseen"],["Nothing"])
        self.assertTrue(all(x["truncated"] for x in self.preview(max_nodes=1)["roots"]))
        self.assertEqual(self.preview(depth=1,focus=["External"])["focus_unseen"],["External"])
        self.assertEqual(self.preview(limit=1)["tasks"],self.preview()["tasks"][:1])

    def test_ambiguity_missing_type_and_cycles(self):
        rows = sample()
        rows[2].pop("type_dependencies")
        rows[4]["dependencies"] = ["A.top"]
        rows.append(row("Shared","Other",mod="Other"))
        self.put(rows,"b")
        r = self.preview(focus=["Shared","A.input"])
        self.assertEqual(r["tasks"][0]["witnesses"][0]["resolution"],"ambiguous")
        self.assertEqual(r["tasks"][1]["witnesses"][0]["edge"],"unknown")
        self.assertFalse(any(t["names"]==["A.step","B.step"] for t in r["tasks"]))

    def test_cross_project_and_active_pins(self):
        self.put([row("Other.top","Goal","Shared"),row("Shared","Other")],"b","elsewhere")
        r = self.preview()
        self.assertEqual(len(r["roots"]),3)
        pin = r["roots"][2]["ref"]
        self.assertEqual(self.preview(peers=[pin])["roots"][1]["name"],"Other.top")
        self.put([row("Other.top","Goal")],"c","elsewhere","another")
        self.assertEqual(len(self.preview()["roots"]),2)
        with self.assertRaises(ValueError):
            self.preview(peers=[pin])
        with self.assertRaises(ValueError):
            plan(self.e,"A.top",peers=["Other.top"])

    def test_expiry_done_release_and_obsolete_claims(self):
        db = self.e.db
        r = self.preview()
        def finish(a, action):
            return queue.note(db,a["task"],a["actor"],a["lease"],action,"Review result")
        with patch("engine.target_queue.time.time",return_value=2000) as clock:
            a = queue.claim(db,r,"scout")["assignment"]
            self.assertNotEqual(a["task"],self.preview()["tasks"][0]["id"])
            with self.assertRaises(ValueError):
                finish(dict(a,actor="other"),"done")
            clock.return_value += 1801
            b = queue.claim(db,r,"scout")["assignment"]
            self.assertEqual(b["task"],a["task"])
            with self.assertRaises(ValueError):
                finish(a,"done")
            finish(b,"release")
            c = queue.claim(db,r,"other")["assignment"]
            finish(c,"blocked")
            self.assertEqual(self.preview()["held_or_finished"],1)
            clock.return_value += 1801
            d = queue.claim(db,r,"other")["assignment"]
            finish(d,"done")
            clock.return_value += 5000
            self.assertEqual(self.preview()["held_or_finished"],1)
            self.assertEqual(queue.history(db,a["task"])["events"][0]["action"],"done")
        pending = queue.claim(db,r,"other")["assignment"]
        self.put(sample(),"b")
        with self.assertRaises(ValueError):
            queue.claim(db,r,"scout")
        with self.assertRaises(ValueError):
            finish(pending,"done")
        finish(pending,"release")
        self.assertEqual(self.preview()["held_or_finished"],0)

    def test_two_agents_racing_on_same_preview(self):
        r = self.preview(limit=1)
        def take(actor):
            db = sqlite3.connect(self.path)
            db.row_factory = sqlite3.Row
            try:
                return queue.claim(db,r,actor)["assignment"]
            finally:
                db.close()
        with ThreadPoolExecutor(2) as pool:
            both = list(pool.map(take,["one","two"]))
        self.assertEqual(sum(x is not None for x in both),1)
        self.assertEqual(len(queue.history(self.e.db)["events"]),1)

    def test_protocol_read_only(self):
        params = dict(ident="A.top",targets=True,label="demo")
        self.assertEqual(dispatch(self.e,"history",params),self.preview())
        for invalid in (dict(claim="x"),dict(max_nodes=4097),dict(depth=21),dict(appendix=True),
                        dict(limit=21),dict(focus=["x"]*13),dict(peers=["x"]*5),
                        dict(peers=["B.top"],targets=False)):
            with self.assertRaises(ValueError):
                dispatch(self.e,"history",dict(params,**invalid))
        self.assertFalse(queue.history(self.e.db)["events"])

    def test_verified_focus_reports_imports_outside_short_walks(self):
        self.put(sample()+[row("External","ExternalType")],"b")
        result = self.preview(depth=1,focus=["External","Missing"],verify_focus=True)
        self.assertEqual(result["focus_unseen"],["Missing"])
        task = result["tasks"][0]
        self.assertEqual(task["kind"],"shared_dependency")
        self.assertEqual(task["witnesses"][0]["resolution"],"audit_path")
        for branch in result["focus_matrix"]:
            self.assertTrue(branch["complete"])
            self.assertEqual(branch["targets"]["Missing"]["state"],"absent_in_graph")
            found = branch["targets"]["External"]
            self.assertEqual(found["state"],"observed")
            self.assertFalse(found["local"])
            self.assertEqual(found["path"][-1],"External")

    def test_verified_focus_does_not_infer_absence(self):
        result = dispatch(self.e,"history",dict(ident="A.top",targets=True,
                          verify_focus=True,focus=["Missing"]))
        for branch in result["focus_matrix"]:
            self.assertFalse(branch["complete"])
            self.assertEqual(branch["targets"]["Missing"]["state"],"unknown")
        with self.assertRaises(ValueError):
            self.preview(verify_focus=True)

    def test_private_assignment_history_roundtrip(self):
        from engine import catalogue
        with TemporaryDirectory() as tmp:
            vault = Path(tmp)/"vault"
            dest = Path(tmp)/"restore"
            before = catalogue.generation(self.path.parent)
            a = queue.claim(self.e.db,self.preview(),"reader")["assignment"]
            during = catalogue.generation(self.path.parent)
            self.assertNotEqual(before,during)
            queue.note(self.e.db,a["task"],"reader",a["lease"],"done","Review only")
            self.assertNotEqual(during,catalogue.generation(self.path.parent))
            catalogue.backup(self.path.parent,vault)
            catalogue.recover(vault,dest)
            restored = Engine(dest/"research.db",readonly=True)
            try:
                self.assertEqual(queue.history(restored.db),queue.history(self.e.db))
                self.assertEqual(plan(restored,"A.top")["held_or_finished"],1)
            finally:
                restored.close()

    def test_smart_get_and_caller_scope(self):
        self.put([row("A.input","Unrelated",mod="Other")],"b","other")
        get = lambda **p: dispatch(self.e,"get",dict(p,compact=True))
        a = get(ident="A.top",module="Demo")
        roles = {n["name"]:n["edge"] for n in a["same_module_sample"]}
        self.assertEqual(roles,{"A.step":"value_only","Shared":"value_only","SharedType":"type"})
        self.assertTrue(a["ref"].startswith("leanref-"))
        supplier = get(ident="A.input",caller=a["ref"])
        self.assertEqual((supplier["label"],supplier["statement"]),("demo","Left"))
        self.assertEqual(get(ident="A.input",module="Other")["statement"],"Unrelated")
        with self.assertRaises(ValueError):
            get(ident="A.input",module="Other",caller=a["ref"])
        with self.assertRaises(ValueError):
            get(ident="A.input",caller=a["ref"],label="other")
        with self.assertRaisesRegex(ValueError,"1..100"):
            dispatch(self.e,"search",dict(query="test",limit=500))
        self.put(sample(),"c")
        with self.assertRaises(ValueError):
            get(ident="A.input",caller=a["ref"])

    def test_smart_get_never_guesses_missing_type_roles(self):
        rows = sample()
        rows[0].pop("type_dependencies")
        self.put(rows,"d")
        result = dispatch(self.e,"get",dict(ident="A.top",compact=True))
        self.assertEqual({e["edge"] for e in result["same_module_sample"]},{"unknown"})

    def test_matrix_only_matches_full_audits_without_discovery(self):
        self.put(sample()+[row("External","ExternalType")],"b")
        params = dict(ident="A.top",peers=["B.top"],module="Demo",focus=["External","Missing"])
        expanded = dispatch(self.e,"history",dict(params,targets=True,verify_focus=True))
        with patch("engine.targets._expand",side_effect=AssertionError("Unexpected discovery")):
            matrix = dispatch(self.e,"history",dict(params,matrix_only=True))
            alone = dispatch(self.e,"history",dict(params,peers=[],matrix_only=True))
        self.assertNotIn("tasks",matrix)
        self.assertEqual(len(matrix["pins"]),1)
        self.assertEqual(len(alone["focus_matrix"]),1)
        self.assertEqual(len(matrix["focus_matrix"]),2)
        for item,ref in zip(matrix["focus_matrix"],expanded["focus_matrix"]):
            self.assertEqual(item["root"],ref["root"])
            self.assertTrue(item["complete"])
            self.assertEqual(item["pin"],0)
            audit = dispatch(self.e,"audit",dict(ident=item["root"],scope="full",require=params["focus"]))
            self.assertIn("reached",item["audit"])
            self.assertIn("graph_axioms",item["audit"])
            self.assertIn("replayed",item["audit"])
            for key,value in item["audit"].items():
                self.assertEqual(value,audit.get(key))
            for name,c in item["targets"].items():
                self.assertNotIn("local",c)
                self.assertEqual(c,{k:ref["targets"][name][k] for k in c})
        with self.assertRaises(ValueError):
            plan(self.e,"A.top",matrix_only=True)
        with self.assertRaises(ValueError):
            plan(self.e,"A.top",module="Wrong")
        with self.assertRaises(ValueError):
            queue.run(self.path,"targets",dict(params,matrix_only=True,claim="reviewer"))

    def test_unknown_parent_explanation_keeps_alternates_untrusted(self):
        from engine.targets import _edge_note
        rows = sample()
        rows[0].pop("type_dependencies")
        self.put(rows,"e")
        def get_parent():
            root = self.preview()["roots"][0]
            return _edge_note(self.e.db,root,{"parent":"A.top"},"Shared","Demo")
        parent = get_parent()
        self.assertIn("lacks a type-edge list",parent["reason"])
        self.assertNotIn("other_pin_lead",parent)
        self.put(sample(),"f","other","wrong-toolchain")
        self.assertNotIn("other_pin_lead",get_parent())
        self.put(sample(),"g","other")
        parent = get_parent()
        other = {"parent":"A.top","owner":"Demo","edge":"unknown"}
        fake = dict(graph_complete=True,missing_count=0,truncated=False,
                    required_paths={"Shared":["A.top","Shared"]},
                    target_paths={"targets":{"Shared":{"incoming":[other]}}})
        with patch.object(self.e,"audit",return_value=fake):
            result = self.preview(matrix_only=True,focus=["Shared"])
        annotated = result["focus_matrix"][0]["targets"]["Shared"]["incoming"][0]
        self.assertEqual(annotated["edge"],"unknown")
        self.assertEqual(annotated["other_pin_lead"],parent["other_pin_lead"])
        alternate = dispatch(self.e,"get",dict(ident=parent["other_pin_lead"],compact=True))
        self.assertEqual(alternate["label"],"other")
        evidence = _edge_note(self.e.db,self.preview()["roots"][0],
                              {"parent":"Unrecorded"},"Shared","Foreign")
        self.assertIn("No parent export",evidence["reason"])

    def test_cli(self):
        def run(*args):
            return json.loads(subprocess.check_output(
                [sys.executable,"-B","-m","engine","--db",str(self.path),*args],
                cwd=Path(__file__).resolve().parents[1],timeout=20))
        self.assertEqual(run("targets","A.top","--label","demo"),self.preview())
        out = run("targets","A.top","--module","Demo","--matrix-only","--focus","Shared")
        self.assertEqual(out["focus_matrix"][0]["targets"]["Shared"]["state"],"observed")
        c = run("targets","A.top","--claim","reader")["assignment"]
        run("target-note",c["task"],"done","--lease",str(c["lease"]),"--actor","reader",
            "--reason","Found a different assumption")
        log = run("target-log",c["task"])
        self.assertEqual([v["action"] for v in log["events"]],["done","claim"])
        self.assertTrue(log["events"][0]["pins"])
