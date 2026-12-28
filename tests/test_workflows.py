import tempfile, unittest
from pathlib import Path
from unittest.mock import patch
from engine import Engine
from engine.lean import _validate
from engine.protocol import dispatch, catalog
from engine.research import make_graph, split_statement
from engine.store import encode

class WorkflowTests(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.e=Engine(Path(tmp.name)/'work.db',config={'imports':['Demo'],'allow_terms':False})
        self.addCleanup(self.e.close)

    def test_named_targets_only(self):
        self.assertEqual(len(catalog()),11)
        req=dict(target='@A.x',names=['A.y'],action='resolve')
        for n in (True,0,-1,5,1.2):
            with self.assertRaises(ValueError):_validate({},dict(req,rounds=n))
        with self.assertRaises(ValueError):_validate(self.e.config,dict(req,target='True'))
        with self.assertRaises(ValueError):dispatch(self.e,'resolve',dict(target='@A.x',names=['B'],profile='missing'))
        with self.assertRaises(ValueError):dispatch(self.e,'resolve',dict(target='@A.x',names=['B'],config={}))

    def test_profile_no_elevation(self):
        self.e.config['profiles']={'a':dict(allow_terms=True,imports=['B'])}
        with self.assertRaises(ValueError):
            self.e.resolve('True',names=['True.intro'],profile='a')
        self.e.config['profiles']['b']=dict(allowed_modules=['Demo'])
        with self.assertRaises(ValueError):
            self.e.resolve('@Bad',names=['True.intro'],profile='b')

    def test_raw_binders(self):
        result=split_statement({'extra':{'binders':[{'type':'Nat'}]}})
        self.assertEqual(result,(['Nat'],'','raw_telescope'))

    def test_expand(self):
        goal='P ∨ False'
        stub=dict(name='And.intro',status='obligations',obligations=[goal])
        step=dict(goal=goal,via='Or.inl',children=[dict(goal='P',via='h')])
        done=dict(name='And.intro',status='kernel_checked',allowed=True,uses_target=False,resolved=[step])
        results=[dict(cached=False,elapsed_s=0.5,rows=[r]) for r in
                 [stub,dict(stub,frontier=['P']),done]]
        with patch('engine.lean.run',side_effect=results) as run:
            r=self.e.resolve('@T',names=['And.intro'],expand=True,rounds=2)
        self.assertEqual(len(r['passes']),2)
        self.assertEqual(len(r['graph']['edges']),3)
        self.assertEqual(r['graph']['checked_applications'],['And.intro'])
        self.assertEqual(run.call_args.args[1]['rounds'],2)
        self.assertIn('Or.inl',run.call_args.args[1]['suppliers'])
        for uses in (None,True):
            self.assertFalse(make_graph('@T',[dict(done,uses_target=uses)])['checked_applications'])

    def test_context(self):
        row=dict(id=1,name='Demo.x',label='a',status='preview',path='test',line=1,statement='β'*500)
        with patch.object(self.e,'search',return_value=[row]),patch('engine.tokens.count',side_effect=len):
            for budget in (32,100,200,300):
                r=self.e.context('x',tokens=150,budget=budget)
                self.assertLessEqual(len(encode(r)),150)
                self.assertLessEqual(len(encode(r).encode()),budget)
            self.assertTrue(r)
            with self.assertRaises(ValueError):self.e.context('x',tokens=0)
