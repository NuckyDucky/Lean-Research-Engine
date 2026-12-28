"""Synthetic worker responses. No external compiler or existing catalogue."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from engine import Engine, ingest, joint, lean, name_index, names
from engine.protocol import dispatch
from engine.store import digest


def declaration(module):
    return dict(module=module, name=module+'.sample', statement='True', kind='theorem',
                tree=['const','True',[]], status='loaded', line=1, axioms=[],
                dependencies=[], type_dependencies=[])


class IndexedPairs(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(TemporaryDirectory())).resolve()
        self.engine = Engine(':memory:')
        self.addCleanup(self.engine.close)
        self.db = self.engine.db

    def fixture(self, label, modules, duplicate=False):
        root = self.home/label
        root.mkdir()
        pairs = {}
        for m in modules:
            src = root/(m+'.lean')
            obj = root/(m+'.olean')
            src.write_text('theorem '+m+'.sample : True := True.intro\n', encoding='utf8')
            obj.write_bytes((label+m).encode())
            pairs[m] = dict(path=str(src), source_sha256=digest(src.read_bytes()),
                            object=str(obj), object_sha256=digest(obj.read_bytes()))
        libraries = [root]
        if duplicate:
            extra = self.home/'second'
            extra.mkdir()
            (extra/(modules[0]+'.olean')).write_bytes(b'shadow')
            libraries.append(extra)

        def response(exe, folder, env, timeout):
            result = dict(rows=[declaration(m) for m in modules])
            raw = json.dumps(dict(results=[result], modules=modules))
            (folder/'response.json').write_text(raw, encoding='utf8')

        config = dict(lean=__file__, lib=libraries, imports=modules, cache=root/'cache')
        with patch.object(lean,'_exec',return_value='Lean (version 4.37.0, mock)'), \
                patch.object(lean,'_invoke',side_effect=response):
            data = lean.run(config, dict(action='extract'))
        return data,pairs

    def test_source_path_is_navigation_only(self):
        data,pairs = self.fixture('x',['First'])
        self.engine.environment(data,'x',{'First':pairs['First']['path']})
        with self.assertRaisesRegex(ValueError, 'pair'):
            ingest.source_binding(self.db,'x',data['fingerprint'],'First')
        with self.assertRaisesRegex(ValueError, 'cached'):
            self.engine.environment(dict(data,receipt=None),'x',pairs)

    def test_worker_binding_and_drift(self):
        data,pairs = self.fixture('example',['First'])
        info = self.engine.environment(data,'example',pairs)
        revision = info['revision']
        self.assertNotEqual(revision, data['fingerprint'])
        read = lambda: ingest.source_binding(self.db,'example',revision,'First')
        current = read()
        self.assertEqual(current['basis'],'operator_pinned_pair')
        for field in ('path','object','receipt'):
            path = Path(current[field])
            original = path.read_bytes()
            path.write_bytes(original+b' ')
            with self.assertRaises(ValueError):
                read()
            path.write_bytes(original)
        old = name_index.lookup(self.db,'First.sample')['items'][0]
        source = Path(current['path'])
        source.write_bytes(source.read_bytes()+b'-- fresh\n')
        pairs['First']['source_sha256'] = digest(source.read_bytes())
        fresh = self.engine.environment(data,'example',pairs)
        self.assertNotEqual(fresh['revision'], revision)
        self.assertFalse(name_index.resolve(self.db,old['ref'])['active'])
        with self.assertRaisesRegex(ValueError,'active'):
            read()

    def test_loaded_rows_and_unique_object(self):
        data,pairs = self.fixture('one',['First'])
        data['rows'][0]['name'] = 'Changed'
        with self.assertRaisesRegex(ValueError, 'receipt'):
            self.engine.environment(data,'one',pairs)
        data,pairs = self.fixture('two',['First'],duplicate=True)
        with self.assertRaisesRegex(ValueError, 'exactly one'):
            self.engine.environment(data,'two',pairs)
        self.assertEqual(self.db.execute('SELECT count(*) FROM snapshot').fetchone()[0],0)

    def test_joint_scope_includes_other_explicit_objects(self):
        refs = []
        for label in ('First','Second'):
            data,pairs = self.fixture(label,[label,'Common'])
            self.engine.environment(data,label,pairs)
            refs.append(name_index.lookup(self.db,label+'.sample')['items'][0]['ref'])
        result = joint.preflight(self.db,refs)
        self.assertEqual(result['coverage']['state'],'complete')
        conflict, = result['collisions']
        self.assertEqual((conflict['kind'],conflict['path']), ('library_object','Common.olean'))

    def test_reviewed_and_dated_pins_retire_with_publication(self):
        data,pairs = self.fixture('x',['First'])
        self.engine.environment(data,'x',pairs)
        pin, = names.appendix(self.db,'First.sample')['items']
        names.decide(self.db,name='Demo.preferred',action='alias',ref=pin['ref'],
                     actor='editor',reason='Reviewed this example',expected='new')
        selectors = [pin['ref'], 'dated:'+pin['dated_name'], 'chosen:Demo.preferred']
        for ident in selectors:
            self.assertEqual(dispatch(self.engine,'get',dict(ident=ident))['id'],pin['id'])
        self.engine.environment(data,'x')
        for ident in selectors:
            with self.assertRaisesRegex(ValueError,'Historical'):
                dispatch(self.engine,'get',dict(ident=ident))

    def test_worker_reuses_only_postings(self):
        record = declaration('First')
        base = dict(toolchain='mock',imports=['First'],rows=[record],fingerprint='r1')
        self.engine.environment(base,'a')
        changed = dict(record,line=8,axioms=['propext'],dependencies=['External'])
        with patch('engine.structural.subhashes',side_effect=AssertionError('recomputed')):
            report = self.engine.environment(dict(base,rows=[changed],fingerprint='r2'),'b')
        self.assertEqual(report['index_reuse']['cache_hits'],1)
        hit, = self.engine.search('First.sample',label='b')
        self.assertEqual(hit['line'],8)
        latest = self.engine.get(hit['id'])['extra']
        self.assertEqual(latest['axioms'],['propext'])
        self.assertEqual(latest['dependencies'],['External'])
        self.assertEqual(self.engine.tree(record['tree'],label='b')[0]['id'],hit['id'])
