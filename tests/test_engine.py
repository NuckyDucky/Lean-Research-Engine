import json
import subprocess
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from engine import Engine
from engine.research import make_graph
from engine.store import encode
from engine.structural import matches

TEXT="""import Mathlib
namespace Demo
/- theorem phantom : False := by sorry -/
/-- Commutative addition of natural numbers. -/
theorem plus (a b : Nat) : a + b = b + a := by exact Nat.add_comm a b
lemma mirror (x y : Nat) : x + y = y + x := by admit
theorem wrong (a b : Nat) : a + b = a + b := by rfl
theorem void (h : False) : False := by exact h
theorem one : let w := x*y
  w = 1 := by sorry
theorem two : let w := x*z
  w = 1 := by sorry
end Demo
"""
class TestEngine(unittest.TestCase):
    def setUp(self):
        temp=tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base=Path(temp.name)
        self.p=self.base/'Core.lean'
        self.p.write_text(TEXT,'utf8')
        self.db=self.base/'test.db'
        self.e=Engine(self.db)
        self.addCleanup(self.e.close)
        self.e.index(self.base,toolchain='4.37.0')
    def ident(self,n):
        return self.e.search('Demo.'+n,exact=True)[0]['id']
    def test_exact(self):
        self.assertFalse(self.e.search('Demo.phantom',exact=True))
        i=self.ident('plus')
        self.assertIn('Commutative',self.e.get(i)['doc'])
        self.assertEqual(self.e.search('commutative addition',imports='Mathlib')[0]['id'],i)
        self.assertFalse(self.e.search('Demo.plus',exact=True,toolchain='4.35.0'))
        self.assertFalse(self.e.search('Demo.plus',exact=True,axioms=[]))
    def test_renamed(self):
        hits=self.e.equivalents(self.ident('plus'))
        self.assertEqual([x['name'] for x in hits],['Demo.mirror'])
        self.assertFalse(self.e.equivalents(self.ident('one')))
        self.assertEqual(self.e.search('(x y : Nat) : x + y = y + x',mode='type')[0]['match'],'source_shape')
    def test_holes(self):
        a=self.e.audit(self.ident('mirror'))
        self.assertEqual(a['axiom_policy'],'unknown')
        self.assertIn('possible proof hole',a['flags'])
        self.assertTrue(any('vacuity' in x for x in self.e.audit(self.ident('void'))['flags']))
    def test_incremental(self):
        i=self.ident('plus')
        self.assertEqual(self.e.index(self.base)['new_texts'],0)
        self.p.write_text(TEXT.replace('plus','different'),'utf8')
        self.assertEqual(self.e.index(self.base)['new_texts'],1)
        self.assertFalse(self.e.search('Demo.plus',exact=True))
        with self.assertRaises(ValueError):self.e.get(i)
        self.assertTrue(self.ident('different'))
        with self.assertRaises(FileNotFoundError):self.e.index(self.base/'absent')
        self.assertTrue(self.ident('different'))
    def test_archive(self):
        zip_path=self.base/'old.zip'
        with zipfile.ZipFile(zip_path,'w') as z:z.writestr('archive/Core.lean',self.p.read_bytes())
        self.assertEqual(self.e.index(zip_path,label='old',toolchain='4.35.0')['new_texts'],0)
        i=self.ident('plus')
        self.assertEqual(len(self.e.get(i)['origins']),2)
        self.assertEqual(len(self.e.search('Demo.plus',exact=True)),1)
        self.assertEqual(self.e.search('Demo.plus',label='old')[0]['toolchain'],'4.35.0')
    def test_tree(self):
        tree=['app',['const','P',[]],['const','P',[]]]
        self.assertTrue(matches(['app','?x','?x'],tree))
        self.assertFalse(matches(['app','?x','?x'],['app','a','b']))
        row=dict(name='test.fake',kind='theorem',statement='P → P',line=1,module='Mock',
                 status='loaded',axioms=['extra'],tree=tree,dependencies=['test.fake','extra'],
                 binders=[dict(prop=True,type='P')],conclusion='P')
        self.e.environment(dict(rows=[row],imports=['Mock'],toolchain='mock',fingerprint='test'))
        found=self.e.tree(['const','P',[]],sub=True)[0]
        self.assertEqual(found['name'],'test.fake')
        self.assertTrue(self.e.tree(['app','?x','?x']))
        self.assertEqual(len(self.e.search('test.fake',hypothesis='P',depends='extra',conclusion='P')),1)
        audit=self.e.audit(found['id'],forbid=['extra'])
        self.assertEqual(audit['axiom_policy'],'fail')
        self.assertFalse(audit['graph_complete'])
        self.assertTrue(audit['back_edges'])
        self.assertIn('extra',audit['forbidden_paths'])
    def test_graph(self):
        r=dict(status='kernel_checked',allowed=True,name='T',uses_target=True)
        self.assertFalse(make_graph('@T',[r])['checked_applications'])
        self.assertFalse(make_graph('@U',[r])['checked_applications'])
        r.update(status='obligations',obligations=['A'])
        g=make_graph('T',[r,r])
        self.assertEqual(len(g['recurring_text'][0]['occurrences']),2)
        self.assertFalse(g['checked_applications'])
    def test_budget(self):
        for x in (32,150,250,500):
            v=self.e.context('Demo.plus',budget=x)
            self.assertLessEqual(len(encode(v).encode()),x)
    def test_protocol(self):
        methods=[('initialize',{'protocolVersion':'2025-11-25'}),('notifications/initialized',{}),
                 ('tools/list',{}),('tools/call',dict(name='search',arguments={'query':'Demo.plus'})),
                 ('tools/call',dict(name='index',arguments={})),('ping',{})]
        reqs=[dict(jsonrpc='2.0',method=m,params=p,**({} if i==1 else {'id':i})) for i,(m,p) in enumerate(methods)]
        out=subprocess.run([sys.executable,'-B','-m','engine','--db',str(self.db),'serve'],
            input=('\n'.join(map(encode,reqs))+'\n').encode(),capture_output=True,check=True)
        replies=list(map(json.loads,out.stdout.splitlines()))
        self.assertEqual([x['id'] for x in replies],[0,2,3,4,5])
        self.assertEqual(len(replies[1]['result']['tools']),11)
        self.assertEqual(json.loads(replies[2]['result']['content'][0]['text'])[0]['name'],'Demo.plus')
        self.assertTrue(replies[3]['result']['isError'])
        self.assertEqual(replies[4]['result'],{})

if __name__=='__main__':unittest.main()
