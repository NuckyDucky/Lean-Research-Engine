"""Name history with scratch SQLite fixtures and no Lean workers."""
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from engine import bulk, name_index as ix
from engine.store import connect, digest, encode, snapshot


class Names(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.data = Path(tmp.name)
        self.path = self.data/'test.db'
        self.db = connect(self.path)
        self.addCleanup(self.db.close)
        self.db.executescript(bulk.SCHEMA)
        self.a = self.body('A')
        self.b = self.body('B')
        self.db.commit()

    def body(self, module):
        body = self.db.execute("INSERT INTO body(format,digest) VALUES('bulk',?)",
                               (module,)).lastrowid
        extra = dict(module=module, dependencies=['Shared',module], type_dependencies=['Shared'])
        if module=='A':
            extra['axioms'] = []
        self.db.execute("""INSERT INTO decl(body,name,line,kind,status,shape,statement,extra)
            VALUES(?,'P.shared',8,'theorem','loaded',?,?,?)""",
            (body, 'shape-'+module, module*400, encode(extra)))
        return body

    def publish(self, label, rev, modules, stamp=1704067200, index=True):
        groups = {m+'-group':[m] for m in modules}
        sid = snapshot(self.db,label,'.',rev=rev,toolchain='4.37.0',origin='environment',
                       meta={'pins': {'import_groups': groups}})
        self.db.execute("UPDATE snapshot SET stamp=? WHERE id=?", (stamp,sid))
        self.db.execute("DELETE FROM file WHERE snap=?", (sid,))
        self.db.executemany("INSERT INTO file VALUES(?,?,?,?)",
                            ((sid,m+'.lean',body,m) for m,body in modules.items()))
        if index:
            ix.install(self.db,sid)

    def test_shared_body_duplicate_name_rollover_and_restore(self):
        with self.db:
            self.publish('one','r1',{'A':self.a,'B':self.b})
            self.publish('two','r1',{'A':self.a})
        a,b,other = ix.lookup(self.db,'P.shared')['items']
        self.assertEqual((a['module'],b['module'],other['label']), ('A','B','two'))
        self.assertEqual((a['group'],a['stamp'],a['line']), ('A-group',1704067200,8))
        self.assertEqual(a['id'],other['id'])
        self.assertNotEqual(a['ref'],other['ref'])
        self.assertEqual(a['dated_name'], 'P.shared__20240101_'+a['ref'][8:20])
        self.assertEqual((a['statement_sha256'],a['statement_preview'],a['type_shape']),
                         (digest(b'A'*400),'A'*300,'shape-A'))
        self.assertEqual((a['axioms'],b['axioms'],b['dependency_count']), ([],None,2))
        self.assertNotIn('dependencies',a)
        self.assertEqual(ix.details(self.db,b['ref'])['dependencies'], ['Shared','B'])
        with self.db:
            self.publish('one','r2',{'A':self.a},stamp=1704153600)
        new, = ix.lookup(self.db,'P.shared',limit=1)['items']
        self.assertNotEqual(new['ref'],a['ref'])
        self.assertEqual(ix.resolve(self.db,a['ref']), dict(a,active=False))
        self.assertEqual(ix.resolve(self.db,other['ref']),other)
        self.assertEqual(ix.lookup(self.db,'P.shared',offset=4)['total'],4)
        with closing(sqlite3.connect(':memory:')) as restored:
            self.db.backup(restored)
            self.assertEqual(ix.resolve(restored,b['ref']), dict(b,active=False))
        with self.db:
            self.publish('one','r1',{'A':self.a,'B':self.b},stamp=1704153600)
        self.assertEqual(ix.resolve(self.db,a['ref']),a)
        self.assertFalse(ix.resolve(self.db,new['ref'])['active'])
        self.assertEqual(ix.lookup(self.db,'P.shared')['total'],4)

    def test_rollback_includes_schema_and_no_source_promotion(self):
        with self.assertRaises(RuntimeError), self.db:
            self.publish('one','r',{'A':self.a})
            raise RuntimeError('abort')
        with self.assertRaisesRegex(ValueError,'not installed'):
            ix.lookup(self.db,'P.shared')
        with self.db:
            source = snapshot(self.db,'src-one','.',rev='source')
            self.db.execute("INSERT INTO file VALUES(?,'A',?,'A')", (source,self.a))
            with self.assertRaisesRegex(ValueError,'environment'):
                ix.install(self.db,source)
            self.publish('one','r1',{'B':self.b},index=False)
            self.assertEqual(ix.backfill(self.db)['files_added'],1)
        with self.assertRaises(RuntimeError), self.db:
            self.publish('one','r2',{'A':self.a})
            raise RuntimeError('abort')
        item, = ix.lookup(self.db,'P.shared')['items']
        self.assertEqual((item['revision'],item['module'],item['active']), ('r1','B',True))
        self.assertFalse(self.db.in_transaction)

    def test_lookup_indexes_and_input_bounds(self):
        with self.db:
            self.publish('one','r1',{'A':self.a})
        for where,arg in [(ix._BY_NAME,'P.shared'),(ix._BY_ID,1)]:
            plan = [row[3] for row in self.db.execute('EXPLAIN QUERY PLAN '+ix._FIELDS+where,(arg,))]
            self.assertFalse(any('SCAN ' in line for line in plan), plan)
            self.assertTrue(any('name_bybody' in line for line in plan),plan)
        self.assertEqual(ix.lookup(self.db,'shared')['total'],0)
        item, = ix.lookup(self.db,'P.shared')['items']
        for ref in ('wrong','leanref-'+'f'*64,'leanref-'+'0'*48+item['ref'][-16:]):
            with self.assertRaises(ValueError):
                ix.resolve(self.db,ref)
        for limit,offset in [(0,0),(101,0),(1,-1),(True,2)]:
            with self.assertRaises(ValueError):
                ix.lookup(self.db,'P.shared',limit,offset)

    def test_apply_command_uses_existing_database(self):
        with self.db:
            self.publish('one','r1',{'A':self.a},index=False)
        raw = subprocess.check_output([sys.executable,'-B','-m','engine.name_index',
                                       '--db',str(self.path),'--apply'])
        self.assertEqual(json.loads(raw)['files_added'],1)
        self.assertEqual(ix.lookup(self.db,'P.shared')['total'],1)
