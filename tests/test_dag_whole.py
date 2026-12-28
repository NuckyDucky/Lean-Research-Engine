"""Exact whole-expression retrieval must include unexpanded bulk records."""
import json
import unittest
import zlib
from unittest.mock import patch

from engine import Engine, bulk
from engine.structural import structural, treehash


class WholeDag(unittest.TestCase):
    def setUp(self):
        e=Engine(":memory:")
        self.addCleanup(e.close)
        self.db=e.db
        self.db.executescript(bulk.SCHEMA)
        for i,label in enumerate(("left","right"),1):
            self.db.execute("INSERT INTO snapshot(id,label) VALUES(?,?)",(i,label))
            self.db.execute("INSERT INTO body(id,format) VALUES(?,'bulk')",(i,))
            self.db.execute("INSERT INTO file(snap,path,body) VALUES(?,'Fixture',?)",(i,i))

    def add(self,i,body,dag=None,tree=None,anchor=None):
        info=json.dumps({"bulk":True,"tree_dag":dag})
        self.db.execute("INSERT INTO decl(id,body,shape,status,extra) VALUES(?,?,?,'loaded',?)",
                        (i,body,treehash(tree) if tree else None,info))
        self.db.execute("INSERT INTO bulk_tree VALUES(?,?)",
                        (i,zlib.compress(json.dumps(tree).encode()) if tree else None))
        self.db.execute("INSERT INTO bulk_refs(rowid,types,deps) VALUES(?,?,'')",
                        (i,bulk.ref(anchor) if anchor else ''))

    def test_packed_and_dag_same_shape(self):
        head=["const","Ω",[]]
        whole=["app",head,head]
        self.add(1,1,tree=whole,anchor="Ω")
        self.add(2,1,dag=[["app",1,1],head],anchor="Ω")
        self.add(3,2,dag=[["app",1,1],head],anchor="Ω")
        self.add(4,1,dag=[["app",1,1],["app",2,2],head],anchor="Ω")
        self.add(5,1,anchor="Ω")
        self.db.execute("PRAGMA query_only=ON")
        with patch("engine.bulk.tree_at",wraps=bulk.tree_at) as read:
            self.assertEqual(structural(self.db,whole,label="left"),[1,2])
            self.assertEqual(read.call_count,1)
        self.assertEqual(structural(self.db,whole,limit=1),[1])
        self.assertEqual(structural(self.db,whole,label="right"),[3])
        self.assertCountEqual(structural(self.db,whole,sub=True,label="left"),[1,2,4])

    def test_without_constant_anchor(self):
        leaf=["bvar",0]
        self.add(1,1,dag=[["lam","default",1,1],leaf])
        self.add(2,1,tree=leaf)
        self.assertEqual(structural(self.db,["lam","default",leaf,leaf]),[1])
        self.assertEqual(structural(self.db,leaf),[2])

    def test_deeper_than_encoder(self):
        node=["const","Deep",[]]
        depth=1100
        dag=[["proj","Product",0,i+1] for i in range(depth)]+[node]
        self.add(1,1,dag=dag,anchor="Deep")
        for _ in range(depth):
            node=["proj","Product",0,node]
        self.assertEqual(structural(self.db,node),[1])
