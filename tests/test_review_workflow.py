"""Exercise local review against a synthetic worker result. No compiler runs."""
from pathlib import Path
import io
import json
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

from engine import Engine, lean, name_index, name_log, names, review, share_cli, sharing
from engine.store import digest


class Reviews(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parents[1])
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.path = self.home/'test.db'
        self.engine = Engine(self.path)
        self.addCleanup(self.engine.close)
        self.db = self.engine.db
        self.drafts = Path(self.command("init",project="team")["drafts"])
        self.src = self.drafts/"Demo.lean"
        self.raw = b"theorem seed : True := True.intro\r\ntheorem exampleResult : True := seed\r\n"
        self.src.write_bytes(self.raw)

    def command(self, op, **args):
        return share_cli.run(self.engine,self.home,op,**args)

    def publish(self, **args):
        defaults = dict(project="team",source=self.src,author="writer",title="Synthetic fixture")
        return self.command("publish",**(defaults | args))

    def accept(self,item,**args):
        defaults = dict(item=item,name="Demo.preferred",expected="new",actor="owner",reason="Reviewed")
        return self.command("accept",**(defaults | args))

    def load(self, *, paired=True, deps=("seed",), axioms=(), label="demo"):
        self.obj = self.home/"Demo.olean"
        self.obj.write_bytes(b"synthetic object")
        pair = dict(path=str(self.src),source_sha256=digest(self.raw),
                    object=str(self.obj),object_sha256=digest(self.obj.read_bytes()))

        def invoke(executable, folder, env, timeout):
            def row(name, children):
                return dict(name=name,module="Demo",line=1,tree=["const","True",[]],
                            kind="theorem",status="loaded",statement="True",dependencies=list(children),
                            axioms=list(axioms),type_dependencies=[])
            rows = [row("seed",[]),row("exampleResult",deps)]
            (folder/"response.json").write_bytes(lean._encode(dict(
                modules=["Demo"],results=[dict(rows=rows)])))

        env = (self.home/"mock",{},"synthetic","0"*64,[self.home])
        with patch.object(lean,"_environment",return_value=env), patch.object(lean,"_invoke",invoke):
            result = lean.run(dict(cache=str(self.home/label),imports=["Demo"]),
                              dict(action="extract",names=["seed","exampleResult"]))
        self.receipt = Path(result["receipt"])
        self.engine.environment(result,label,{"Demo":pair if paired else str(self.src)})
        return next(x["ref"] for x in name_index.lookup(self.db,"exampleResult")["items"]
                    if x["label"]==label and x["active"])

    def test_preview_and_checked_out_bytes_are_isolated(self):
        share = self.publish()
        item = share["id"]
        self.assertEqual(share["evidence"],"preview")
        self.src.write_bytes(b"later edit")
        self.assertEqual(self.command("show",item=item,include_code=True)["code"].encode(),self.raw)
        out = dict(item=item,project="team",filename="Copy.lean")
        checked = Path(self.command("checkout",**out)["path"])
        self.assertEqual(checked.read_bytes(),self.raw)
        self.assertEqual(checked.stat().st_nlink,1)
        with self.assertRaises(FileExistsError):
            self.command("checkout",**out)
        with self.assertRaises(ValueError):
            self.command("checkout",**(out | dict(filename="../Escape.lean")))
        with self.assertRaises(ValueError):
            self.accept(item)
        with self.assertRaises(ValueError):
            self.command("audit",item=item)
        with self.assertRaises(ValueError):
            self.command("withdraw",item=item,actor="reviewer")
        self.command("withdraw",item=item,actor="writer")
        self.assertEqual(self.command("prune")["pruned"],1)
        self.assertEqual(checked.read_bytes(),self.raw)
        self.assertEqual(self.src.read_bytes(),b"later edit")
        self.assertIsNone(self.db.execute("SELECT code FROM shared_item").fetchone()[0])

    def test_authorized_paths_and_bytes(self):
        outside = self.home/"External.lean"
        outside.write_bytes(self.raw)
        for options in (dict(source=outside),dict(source=self.drafts/".."/"Demo.lean"),
                        dict(project=".."),dict(project="CON"),dict(ttl_hours=0),
                        dict(ttl_hours=True),dict(ttl_hours=721)):
            with self.assertRaises(ValueError):
                self.publish(**options)
        self.engine._scan([(str(outside),self.raw,"0")],self.home,"local","","rev","","worktree")
        self.assertEqual(self.publish(source=outside)["source_revision"],"rev")
        outside.write_bytes(b"change")
        with self.assertRaises(ValueError):
            self.publish(source=outside)
        for value in (b"\xff",b"x"*(sharing.MAX_BYTES+1)):
            self.src.write_bytes(value)
            with self.assertRaises(ValueError):
                self.publish()

    def test_hardlink_integrity(self):
        sample = self.home/"sample"
        sample.write_bytes(b"link test")
        try:
            os.link(sample,self.home/"sample-link")
        except OSError as err:
            self.skipTest("Hardlink probe failed: "+str(err.errno))
        item = self.publish()
        entry = item["links"]
        view = Path(entry["view"])
        source = Path(entry["source"])
        self.assertTrue(source.samefile(view/"snapshot"))
        self.assertFalse(source.samefile(self.src))
        self.assertEqual(source.read_bytes(),self.raw)
        with self.assertRaises(ValueError):
            self.publish(source=source)
        self.assertEqual(self.command("link",item=item["id"]),entry)
        self.command("withdraw",item=item["id"],actor="writer")
        self.assertEqual(self.command("prune")["released_links"],1)
        self.assertFalse(view.exists())
        self.assertEqual(self.src.stat().st_nlink,1)

    def test_link_failure_retains_assignments_and_prune_preserves_unrelated_file(self):
        with patch.object(review.os,"link",side_effect=PermissionError("links disabled")):
            entry = self.publish(ttl_hours=1)
            self.assertIn("link_error",entry)
            item = entry["id"]
            for _ in range(2):
                task = self.command("assign",item=item,actor="reviewer",task="Review the proof")
                self.assertIn("link_error",task)
            self.assertEqual(len(self.command("inbox",actor="reviewer")["assignments"]),1)
        unexpected = self.drafts.parent/"views"/item/"source.lean"
        unexpected.write_bytes(self.raw)
        with self.assertRaises(ValueError):
            self.command("link",item=item)
        with self.db:
            self.db.execute("UPDATE shared_item SET expires=1")
        result = self.command("prune")
        self.assertEqual(result["inspect_manually"],[item])
        self.assertEqual(unexpected.read_bytes(),self.raw)
        self.assertEqual(self.command("inbox",actor="reviewer")["assignments"],[])

    def test_real_binding_audit_feedback_and_atomic_accept(self):
        ref = self.load()
        entry = self.publish(ref=ref,ttl_hours=1)
        self.assertEqual(entry["declarations"],2)
        self.assertEqual(entry["basis"],"operator_pinned_pair")
        item = entry["id"]
        checks = dict(require=["seed"],forbid=["sorryAx"])
        reader = Engine(self.path,readonly=True)
        self.addCleanup(reader.close)
        result = share_cli.mcp(reader,"audit",item,**checks)
        self.assertTrue(result["eligible"])
        self.assertEqual(result["audit"]["reached"],1)
        with self.assertRaises(ValueError):
            share_cli.mcp(reader,"accept",item)
        self.assertFalse(reader.db.in_transaction)
        issue = self.command("feedback",item=item,actor="reader",kind="correction",message="Check source")
        with self.assertRaisesRegex(ValueError,"outstanding"):
            self.accept(item)
        self.command("feedback",item=item,actor="writer",kind="resolved",target=issue["entry"]["id"])
        for conditions in (dict(require=["unknown"]),dict(forbid=["seed"]),dict(expected="f"*64)):
            with self.assertRaises(ValueError):
                self.accept(item,**conditions)
        self.assertEqual(name_log.verify(self.db,"Demo.preferred")["head"],"new")
        accepted = self.accept(item,**checks)
        chosen = names.pin(self.db,accepted["selector"])
        self.assertEqual(chosen,names.pin(self.db,ref))
        self.assertEqual(accepted["graph_sha256"],result["audit"]["graph_sha256"])
        report = self.command("show",item=item)
        self.assertEqual(report["expires"],sharing.NO_EXPIRY)
        self.assertEqual(report["decision"]["event"],accepted["head"])
        with self.assertRaises(ValueError):
            self.command("withdraw",item=item,actor="writer")
        self.assertEqual(self.command("prune")["pruned"],0)
        self.assertEqual(self.src.read_bytes(),self.raw)

    def test_drift_and_rollover(self):
        ref = self.load()
        wrong = self.drafts/"Copy.lean"
        wrong.write_bytes(self.raw)
        with self.assertRaises(ValueError):
            self.publish(ref=ref,source=wrong)
        item = self.publish(ref=ref)["id"]
        for path in (self.src,self.obj,self.receipt):
            saved = path.read_bytes()
            path.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                self.accept(item)
            with self.assertRaises(ValueError):
                self.publish(ref=ref)
            path.write_bytes(saved)
        unpaired = self.load(paired=False)
        self.assertEqual(self.command("show",item=item)["state"],"historical")
        with self.assertRaises(ValueError):
            self.publish(ref=unpaired)
        with self.assertRaises(ValueError):
            self.accept(item)
        self.assertEqual(self.load(),ref)
        self.assertTrue(self.command("audit",item=item)["eligible"])

    def test_incomplete_graph_and_report_mismatch(self):
        for label,params in (("missing",dict(deps=["absent"])),("mismatch",dict(axioms=["propext"])),
                             ("hole",dict(axioms=["sorryAx"]))):
            with self.subTest(label=label):
                item = self.publish(ref=self.load(label=label,**params))["id"]
                self.assertFalse(self.command("audit",item=item)["eligible"])
                with self.assertRaises(ValueError):
                    self.accept(item)

    def test_change_between_audit_and_decision(self):
        item = self.publish(ref=self.load())["id"]
        old = review.audit_item
        def mutate(*args,**kwargs):
            report = old(*args,**kwargs)
            self.src.write_bytes(b"changed")
            return report
        with patch.object(review,"audit_item",mutate):
            with self.assertRaises(ValueError):
                self.accept(item)
        self.assertIsNone(review.active(self.db,item)["accepted"])
        self.assertEqual(name_log.verify(self.db,"Demo.preferred")["head"],"new")

    def test_concurrent_catalogue_change_aborts_decision(self):
        item = self.publish(ref=self.load())["id"]
        other = Engine(self.path)
        self.addCleanup(other.close)
        old = review.audit_item
        def change(*args,**kwargs):
            report = old(*args,**kwargs)
            review.assign(other.db,item,"reviewer","Recheck")
            return report
        with patch.object(review,"audit_item",change):
            with self.assertRaisesRegex(ValueError,"Catalogue changed"):
                self.accept(item)
        self.assertIsNone(review.active(self.db,item)["accepted"])
        self.assertTrue(self.accept(item)["accepted"])

    def test_cli_and_mcp_read_the_same_item(self):
        from engine.__main__ import main
        from engine.protocol import dispatch
        def cli(*args):
            argv = ["engine","--db",str(self.path),"share",*args]
            out = io.TextIOWrapper(io.BytesIO())
            self.addCleanup(out.close)
            with patch.object(sys,"argv",argv), patch.object(sys,"stdout",out):
                self.assertIsNone(main())
                return json.loads(out.buffer.getvalue())
        item = cli("publish","team",str(self.src),"--author","writer","--title","Draft")["id"]
        cli("feedback",item,"up","--actor","reviewer")
        reader = Engine(self.path,readonly=True)
        self.addCleanup(reader.close)
        result = dispatch(reader,"stats",dict(share="show",query=item,include_code=True))
        self.assertEqual(result,cli("show",item,"--include-code"))
        self.assertEqual(result["feedback"]["score"],1)
        with self.assertRaises(ValueError):
            dispatch(reader,"stats",dict(share="withdraw",query=item))
        self.assertFalse(reader.db.in_transaction)


if __name__=="__main__":
    unittest.main()
