"""Synthetic snapshot and trusted worker boundary checks. No compiler required."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from engine import Engine, lean
from engine.protocol import dispatch


class Portable(unittest.TestCase):
    def setUp(self):
        self.e = Engine(':memory:')
        self.addCleanup(self.e.close)
        self.rows = []
        for name, deps, types in [
            ('Example.root', ['Example.step','Base.typ'], ['Base.typ']),
            ('Example.step', ['Base.typ','Detail.proof'], ['Base.typ']),
            ('Base.typ', [], []), ('Detail.proof', [], []),
        ]:
            self.rows.append(dict(name=name, module=name.split('.')[0], kind='theorem',
                                  line=1, statement='True', status='loaded', axioms=[],
                                  tree=['const','True',[]], dependencies=deps,
                                  type_dependencies=types, universes=['u']))
        self.load('complete',self.rows)

    def load(self, label, rows):
        self.e.environment(dict(rows=rows, imports=['Example'], fingerprint='a'*64,
                                toolchain='mock'), label)

    def audit(self, label='complete', **kwargs):
        return dispatch(self.e, 'audit', dict(ident='Example.root', label=label,
                         scope='full', module_prefix='Detail', **kwargs))

    def test_paths_and_open_consumer(self):
        audit=self.audit(require=['Base.typ'], forbid=['Detail.proof'])
        self.assertTrue(audit['graph_complete'])
        self.assertEqual(audit['module_trace']['count'], 1)
        self.assertIn('Base.typ',audit['consumer_paths']['type']['required_paths'])
        self.assertIn('Detail.proof',audit['consumer_paths']['value_only']['forbidden_paths'])
        result=self.audit(suppliers=['Example.step'],consumer=True)
        self.assertEqual(result['combined']['removed_prefix_names'],1)
        self.assertFalse(result['consumer']['kernel_checked'])
        self.assertIn('type_of% (@_root_.Example.step.{uCut1_0})',result['consumer']['source'])
        self.assertEqual(result['consumer']['manifest']['imports'], ['Example'])

    def test_incomplete_closure_does_not_mix_labels(self):
        self.load('partial',self.rows[:-1])
        result=self.audit('partial', forbid=['Other.name'])
        self.assertFalse(result['graph_complete'])
        self.assertEqual(result['forbidden_status'],'unknown')
        with self.assertRaisesRegex(ValueError,'Incomplete dependency graph'):
            self.audit('partial',suppliers=['Example.step'])
        with self.assertRaisesRegex(ValueError,'supplier impact'):
            self.audit(consumer=True)

    def test_local_cache_requires_unchanged_objects(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            lib=root/'lib'
            lib.mkdir()
            obj=lib/'Example.olean'
            obj.write_bytes(b'old')
            config=dict(lean=__file__,lib=[lib],imports=['Example'],cache=root/'cache')
            def invoke(exe,folder,env,timeout):
                payload=dict(modules=['Example'],results=[dict(rows=self.rows)])
                (folder/'response.json').write_text(json.dumps(payload),encoding='utf-8')
            with patch.object(lean,'_exec',return_value='Lean (version 4.37.0, mock)'), \
                    patch.object(lean,'_invoke',side_effect=invoke) as worker:
                self.assertFalse(lean.run(config,dict(action='extract'))['cached'])
                self.assertTrue(lean.run(config,dict(action='extract'))['cached'])
                obj.write_bytes(b'changed')
                self.assertFalse(lean.run(config,dict(action='extract'))['cached'])
                self.assertEqual(worker.call_count,2)
