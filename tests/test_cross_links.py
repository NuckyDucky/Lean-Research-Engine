"""Synthetic direct and streaming publications. No Lean process required."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from engine import Engine, bulk, name_index, names
from engine.protocol import dispatch
from engine.store import encode


def row(name, module, deps, types, head='True'):
    return dict(name=name, module=module, kind='theorem', statement=head, line=1, doc='',
                status='loaded', tree=['const',head,[]], dependencies=deps, type_dependencies=types)


class CrossLinks(unittest.TestCase):
    def setUp(self):
        self.e = Engine(':memory:')
        self.addCleanup(self.e.close)
        self.db = self.e.db
        self.seed = row('Example.seed','Example',[],[])
        caller = row('Example.user','Example',['Example.seed'],[])
        self.e.environment(dict(toolchain='test',imports=[],fingerprint='first',rows=[self.seed,caller]),'source')
        self.ref = name_index.lookup(self.db,'Example.seed')['items'][0]['ref']

    def streamed(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        plan = dict(modules=['Second'], compiler='test', toolchain='test')
        (root/'plan.json').write_bytes(encode(plan).encode())
        rows = [row('Example.seed','Second',[],[],'False'),
                row('Second.type','Second',['Example.seed'],['Example.seed'],'False'),
                row('Second.typo','Second',['Example.seedExtra'],[])]
        raw = b''.join(encode(r).encode()+b'\n' for r in rows)
        (root/'Second.jsonl').write_bytes(raw)
        entry = dict(module='Second', file='Second.jsonl', imports=[], compiler='test', toolchain='test',
                     bytes=len(raw), count=len(rows))
        (root/'manifest.jsonl').write_bytes(encode(entry).encode()+b'\n')
        loader = bulk.Loader(self.db, root,'streamed',pins=dict(import_groups=dict(example=['Second'])))
        self.assertTrue(loader.poll())
        loader.publish()

    def links(self, ident, **args):
        return dispatch(self.e,'history',dict(ident=ident,appendix=True,links=True,**args))['links']

    def test_cross_profile_edges_and_exact_shape_selection(self):
        self.streamed()
        self.db.execute('PRAGMA query_only=ON')
        data = self.links(self.ref)
        self.assertTrue(data['bulk_postings'])
        users = data['callers']['items']
        self.assertEqual([(u['name'],u['edge']) for u in users],
                         [('Example.user','value_only'),('Second.type','type')])
        self.assertEqual(name_index.resolve(self.db,users[1]['ref'])['group'],'example')
        self.assertEqual([u['name'] for u in data['other_names']['items']],['Example.user','Second.typo'])
        unpinned = self.links('Example.seed')
        self.assertEqual(unpinned['other_names']['total'],3)
        self.assertEqual(names.appendix(self.db,'*')['items'][0]['type_shapes'],2)
        end = self.links(self.ref, offset=2)['callers']
        self.assertEqual((end['total'],end['items']),(2,[]))

    def test_only_active_callers_and_unindexed_dependency(self):
        data = self.links('Example.seed')
        self.assertFalse(data['bulk_postings'])
        self.assertEqual(data['callers']['total'],1)
        changed = row('Other.user','Other',['Imported.unknown'],None)
        self.e.environment(dict(toolchain='test',imports=[],fingerprint='second',rows=[changed]),'source')
        self.assertEqual(self.links('Example.seed')['callers']['total'],0)
        user, = self.links('Imported.unknown')['callers']['items']
        self.assertEqual(user['edge'],'unknown')
        self.assertFalse(name_index.resolve(self.db,self.ref)['active'])
