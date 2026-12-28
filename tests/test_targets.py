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

    def test_cli(self):
        def run(*args):
            return json.loads(subprocess.check_output(
                [sys.executable,"-B","-m","engine","--db",str(self.path),*args],
                cwd=Path(__file__).resolve().parents[1],timeout=20))
        self.assertEqual(run("targets","A.top","--label","demo"),self.preview())
        c = run("targets","A.top","--claim","reader")["assignment"]
        run("target-note",c["task"],"done","--lease",str(c["lease"]),"--actor","reader",
            "--reason","Found a different assumption")
        log = run("target-log",c["task"])
        self.assertEqual([v["action"] for v in log["events"]],["done","claim"])
        self.assertTrue(log["events"][0]["pins"])
