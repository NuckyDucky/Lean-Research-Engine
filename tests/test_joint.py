"""Offline joint import checks, no compiler and no catalogue services."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from engine import joint, name_index
from engine.store import connect, digest, snapshot


class Joint(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.data = Path(tmp.name)
        self.db = connect(self.data/'catalogue.db')
        self.addCleanup(self.db.close)

    def publish(self,label,modules,groups=None):
        groups = groups or {}
        rev = digest(label.encode())
        refs = []
        with self.db:
            sid = snapshot(self.db,label,'.',rev=rev,toolchain='4.37.0',origin='environment',
                           meta=dict(pins=dict(import_groups=groups)))
            names = []
            for i,m in enumerate(modules):
                body = self.db.execute("INSERT INTO body(format,digest) VALUES('bulk',?)",
                                       (label+':'+m,)).lastrowid
                path = str(self.data/label/(m+'.lean'))
                self.db.execute('INSERT INTO file VALUES(?,?,?,?)',(sid,path,body,m))
                for j in range(2):
                    name = f'{label}.D{i}.{j}'
                    self.db.execute("""INSERT INTO decl(body,name,kind,status,statement,extra)
                        VALUES(?,?,'theorem','loaded','True','{}')""",(body,name))
                    names.append(name)
            name_index.install(self.db,sid)
            for name in names:
                refs.append(name_index.lookup(self.db,name)['items'][0]['ref'])
        return refs

    def test_distinct_declarations_same_owner_dedup_and_readonly(self):
        a,b = self.publish('test',['Sample'])
        self.db.execute('PRAGMA query_only=ON')
        self.db.execute('BEGIN')
        result = joint.preflight(self.db,[a,b,a])
        self.assertTrue(self.db.in_transaction)
        self.db.rollback()
        self.assertEqual(result['collision_count'],0)
        self.assertEqual(result['coverage']['state'],'unavailable')
        self.assertEqual(result['state'],'incomplete')
        one, = result['modules']
        self.assertEqual(one['refs'],[a,b])

    def test_windows_exact_and_casefold_distinct_group_conflicts(self):
        a = self.publish('one',['Root.One','Root.Two'],{'base':['Root.One','Root.Two']})
        b = self.publish('two',[r'Root\One','root/two'],{'variant':[r'Root\One','root/two']})
        result = joint.preflight(self.db,[a[0],b[0],a[2],b[2]])
        self.assertEqual(result['state'],'conflict')
        self.assertEqual([r['match'] for r in result['collisions']],['exact','windows_casefold'])
        self.assertEqual(result['collisions'][0]['owners'],[0,1])
        first = joint.preflight(self.db,[a[0],b[0],a[2],b[2]],1)
        self.assertEqual((first['collision_count'],len(first['collisions']),first['truncated']),(2,1,True))

    def test_same_module_hidden_by_different_declaration_names(self):
        from engine.names import appendix
        a = self.publish('first',['Sample'],{'one':['Sample']})
        b = self.publish('second',['Sample'],{'two':['Sample']})
        result = appendix(self.db,a[0],joint=[b[1]])['joint']
        self.assertEqual(result['state'],'conflict')
        self.assertEqual(result['collisions'],[dict(kind='module_path',path='Sample.olean',
                                                    owners=[0,1],match='exact')])
        self.assertEqual([m['group'] for m in result['modules']],['one','two'])

    def test_overlap_with_distinct_outputs(self):
        refs = self.publish('project',['A','B'])
        with self.db:
            self.db.execute("""INSERT INTO decl(body,name,kind,status,statement,extra)
                SELECT id,'Repeat','theorem','loaded','True','{}' FROM body""")
        result = joint.preflight(self.db,[refs[0],refs[2]])
        self.assertEqual(result['state'],'review_names')
        self.assertEqual(result['overlap']['count'],1)
        self.assertEqual(result['overlap']['sample'],[dict(name='Repeat',owners=[0,1])])

    def test_not_a_conflict_until_flattened(self):
        refs = self.publish('separate',['A.Same','B.Same'])
        result = joint.preflight(self.db,[refs[0],refs[2]])
        self.assertEqual(result['collision_count'],0)
        warning, = result['warnings']
        self.assertEqual(warning['kind'],'flattened_filename')

    def test_input_rejection_and_historical(self):
        refs = self.publish('gone',['M'])
        for value in (None,[],refs*17,[refs[0]],[refs[0],'bad'],refs[0]):
            with self.assertRaises(ValueError):
                joint.preflight(self.db,value)
        for limit in (0,101,True):
            with self.assertRaises(ValueError):
                joint.preflight(self.db,refs,limit)
        with self.db:
            self.db.execute("UPDATE snapshot SET rev='retired'")
        with self.assertRaisesRegex(ValueError,'active'):
            joint.preflight(self.db,refs)
        self.assertFalse(self.db.in_transaction)
