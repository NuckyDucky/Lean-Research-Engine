"""Input compatibility across the CLI, local MCP dispatcher and PowerShell wrapper."""
import json
import os
import sys
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import MagicMock

from engine import Engine
from engine.__main__ import parser
from engine.protocol import dispatch, catalog


class Convenience(unittest.TestCase):
    def setUp(self):
        self.e = Engine(":memory:")
        self.addCleanup(self.e.close)
        c = ["const", "Demo.head", []]
        def row(name):
            return dict(name=name, kind="theorem", statement="head head", line=1,
                        module="Demo", status="loaded", axioms=[], tree=["app", c, c],
                        dependencies=[], binders=[], conclusion="head head")
        data=dict(rows=[row("Demo.item"), row("Other.item"), row("Other.single")],
                  fingerprint="abc", imports=["Demo"], toolchain="4.37.0")
        self.e.environment(data,"old")
        self.e.environment(data,"new")
        self.e.db.execute("PRAGMA query_only=ON")

    def test_name_and_id(self):
        hit=dispatch(self.e,"get",dict(ident="Demo.item",label="old"))
        for ref in (hit["id"],str(hit["id"])):
            self.assertEqual(dispatch(self.e,"get",dict(ident=ref,label="old")),hit)
        self.assertEqual(dispatch(self.e,"get",dict(ident="single",label="new"))["name"],"Other.single")
        for bad in [True,0,-1,1.0,"",2**65]:
            with self.assertRaises(ValueError):
                dispatch(self.e,"get",dict(ident=bad))

    def test_ambiguity_and_no_match(self):
        for args in [dict(ident="Demo.item"),dict(ident="item",label="old")]:
            with self.assertRaisesRegex(ValueError,"Ambiguous.*(--label|fully qualified)"):
                dispatch(self.e,"history",args)
        with self.assertRaisesRegex(ValueError,"No active declaration.*search"):
            dispatch(self.e,"get",dict(ident="Demo.item",label="missing"))
        with self.assertRaisesRegex(ValueError,"right-label"):
            dispatch(self.e,"compare",dict(left=1,right="Demo.item"))

    def test_pin_same_id_different_snapshots(self):
        args=dict(ident="Demo.item",label="old")
        h=dispatch(self.e,"history",dict(args,against="new"))
        self.assertEqual(h["base"]["label"],"old")
        self.assertEqual(h["other_occurrences"][0]["label"],"new")
        comp=dispatch(self.e,"compare",dict(left="Demo.item",right="Demo.item",
                                            label="old",right_label="new"))
        self.assertEqual([comp[k]["label"] for k in ("left","right")],["old","new"])
        self.assertTrue(dispatch(self.e,"equivalents",args))
        self.assertTrue(dispatch(self.e,"audit",args)["graph_complete"])
        self.assertNotIn("get",vars(self.e))

    def test_compare_defaults_named_right_only(self):
        from engine.convenience import bind_refs
        args=dict(left="Demo.item",right="Demo.item",label="old")
        expected=dispatch(self.e,"compare",dict(args,right_label="old"))
        self.assertEqual(dispatch(self.e,"compare",args),expected)
        self.assertEqual([expected[k]["label"] for k in ("left","right")],["old","old"])
        self.assertNotIn("right_label",args)
        for ref in (1,"1"):
            self.assertIs(type(bind_refs(self.e,"compare",dict(args,right=ref))["right"]),int)
        with self.assertRaisesRegex(ValueError,"No active declaration"):
            dispatch(self.e,"compare",dict(args,right="Demo.missing"))
        with self.assertRaisesRegex(ValueError,"Ambiguous right"):
            dispatch(self.e,"compare",dict(args,right="item"))

    def test_tree_aliases(self):
        for pattern in ["Demo.head",'"Demo.head"',["c","Demo.head","_"],
                        '["c","Demo.head","_"]',["app",["c","Demo.head",[]],"?x"]]:
            hits=dispatch(self.e,"tree",dict(pattern=pattern,sub=True,label="new"))
            self.assertEqual(len(hits),3)
        for pattern in [[],{},["c","X"],["const","X",1],["bogus"],["app","X",[]],"[bad"]:
            with self.assertRaises(ValueError):
                dispatch(self.e,"tree",dict(pattern=pattern))

    def test_options(self):
        parsed=vars(parser().parse_args(["audit","123","--scope","full","--require","Demo.dep"]))
        for k in ("command","db","config"): parsed.pop(k)
        e=MagicMock()
        dispatch(e,"audit",parsed)
        e.audit.assert_called_once_with(ident=123,scope="full",require=["Demo.dep"])
        params={r["name"]:r["inputSchema"]["properties"] for r in catalog()}
        self.assertIn("anyOf",params["get"]["ident"])
        self.assertIn("anyOf",params["tree"]["pattern"])
        with self.assertRaises(ValueError):
            dispatch(e,"audit",dict(ident=1,config={"allow_terms":True}))

    @unittest.skipUnless(shutil.which("pwsh"),"PowerShell required")
    def test_absolute_config_outside_checkout(self):
        wrapper=Path(__file__).resolve().parents[1]/"research.ps1"
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            db=root/"empty.db"
            Engine(db).close()
            (root/"caller config.json").write_text("{}",encoding="utf8")
            config = str(root / "caller config.json")
            # Keep drive-letter paths separate from options in pwsh -File.
            result=subprocess.run(["pwsh","-NoProfile","-File",str(wrapper),
                                   "--db",str(db),"--config",config,"stats"],cwd=root,
                                  capture_output=True,timeout=30,
                                  env=dict(os.environ,LEAN_RESEARCH_PYTHON=sys.executable))
            self.assertEqual(result.returncode,0,result.stderr)
            json.loads(result.stdout)
