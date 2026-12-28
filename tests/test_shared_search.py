"""Temporary sharing read paths, including stale pins and scope collisions."""
from pathlib import Path
import tempfile
import unittest

from engine import feedback, link_index, name_index, shared_search as search, sharing
from engine.store import connect, digest, encode, snapshot


class SharedSearch(unittest.TestCase):
    def setUp(self):
        self.db = connect(':memory:')
        self.addCleanup(self.db.close)
        self.assertEqual(search.find(self.db)['items'], [])
        sharing.ensure(self.db)

    def test_published_preview_in_disposable_workspace(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parents[1]) as tmp:
            home = Path(tmp).resolve()
            drafts = sharing.init(home, 'review')['drafts']
            source = Path(drafts)/'Fixture.lean'
            data = b'theorem sample : True := True.intro\n'
            source.write_bytes(data)
            item = sharing.publish(self.db, data=home, project='review', source=source,
                                   author='A', title='Draft')
            hit, = search.find(self.db, 'sample')['items']
            self.assertEqual((hit['id'], hit['state']), (item['id'], 'preview'))
            shown = search.inspect(self.db, item['id'], include_code=True)
            self.assertEqual(shown['code'].encode(), data)
            sharing.withdraw(self.db, item['id'], 'A')
            self.assertEqual(search.find(self.db)['total'], 0)

    def share(self, title, project='review', code=b'preview', ref=None):
        ident = digest(title.encode())
        self.db.execute("""INSERT INTO shared_item(id,project,title,author,paper,module,
                created,expires,code,source_sha256,ref,label,revision,evidence)
                VALUES(?,?,?,'A','paper','A',?,253402300799,?,?,?,?,?,?)""",
                (ident, project, title, len(title), code, digest(code), ref,
                 'demo' if ref else None, 'r1' if ref else None, 'loaded' if ref else 'preview'))
        self.db.execute("""INSERT INTO shared_decl VALUES(?, 'K.entry', 1, 'Nat = Nat', 'theorem', ?)""",
                        (ident, self.ids['A'] if ref else None))
        self.db.commit()
        return ident

    def loaded(self):
        self.ids = {}
        sid = snapshot(self.db, 'demo', '.', rev='r1', origin='environment', toolchain='mock',
                       meta=dict(pins=dict(import_groups={'one': ['A', 'Base', 'Use'], 'two': ['B']})))
        for m, name, deps in [('Base', 'K.seed', []), ('A', 'K.entry', ['K.seed']),
                              ('Use', 'K.use', ['K.entry']), ('B', 'K.seed', [])]:
            body = self.db.execute("INSERT INTO body(format,digest) VALUES('bulk',?)", (m,)).lastrowid
            self.db.execute('INSERT INTO file VALUES(?,?,?,?)', (sid, m+'.lean', body, m))
            self.ids[m] = self.db.execute("""INSERT INTO decl(body,name,kind,line,status,statement,extra)
                VALUES(?,?,'theorem',1,'loaded','Nat = Nat',?)""",
                (body, name, encode(dict(dependencies=deps)))).lastrowid
        name_index.install(self.db, sid)
        link_index.refresh(self.db, sid)
        self.ref = name_index.lookup(self.db, 'K.entry')['items'][0]['ref']
        return self.share('loaded module', ref=self.ref)

    def test_current_pin_neighbors_and_readonly_transactions(self):
        item = self.loaded()
        self.db.execute('PRAGMA query_only=ON')
        self.db.execute('BEGIN')
        result = search.inspect(self.db, item)
        self.assertTrue(self.db.in_transaction)
        self.db.rollback()
        self.assertEqual(result['state'], 'current')
        self.assertEqual(result['get']['ident'], self.ref)
        self.assertEqual(result['audit']['label'], 'demo')
        self.assertEqual(result['proof_shape']['incoming'], 1)
        row, = result['declarations']
        self.assertEqual(row['ref'], self.ref)
        for key, module in [('suppliers','Base'), ('users','Use')]:
            neighbor, = row['proof_links'][key]
            self.assertEqual(neighbor['id'], self.ids[module])
            pin = name_index.resolve(self.db, neighbor['ref'])
            self.assertEqual((pin['group'], pin['module']), ('one', module))
        self.assertEqual(search.find(self.db, self.ref)['items'][0]['id'], item)
        self.assertFalse(self.db.in_transaction)

    def test_rollover_keeps_historical_without_links(self):
        item = self.loaded()
        self.db.execute("UPDATE snapshot SET rev='r2'")
        result = search.inspect(self.db, item)
        self.assertEqual(result['state'], 'historical')
        self.assertFalse(result['pin']['active'])
        self.assertNotIn('get', result)
        self.assertNotIn('proof_shape', result)
        self.assertNotIn('proof_links', result['declarations'][0])

    def test_stale_link_checkpoint_and_default_sqlite_rows(self):
        item = self.loaded()
        self.db.execute("DELETE FROM state WHERE key GLOB 'proof-links:*'")
        self.db.row_factory = None
        self.assertEqual(search.find(self.db)['total'], 1)
        result = search.inspect(self.db, item)
        self.assertEqual(result['state'], 'current')
        self.assertNotIn('proof_shape', result)
        self.assertNotIn('proof_links', result['declarations'][0])
        self.assertIsNone(self.db.row_factory)

    def test_accepted_preview_survives_review_deadline_without_promotion(self):
        item = self.share('Accepted')
        self.db.execute("UPDATE shared_item SET expires=1,accepted=1")
        self.assertEqual(search.find(self.db)['total'], 1)
        result = search.inspect(self.db, item)
        self.assertEqual(result['state'], 'preview')
        self.assertNotIn('get', result)
        self.assertNotIn('proof_shape', result)

    def test_mismatched_name_label_or_group_does_not_link(self):
        item = self.loaded()
        self.db.execute("UPDATE shared_item SET label='other'")
        self.assertEqual(search.inspect(self.db, item)['state'], 'unresolved')
        self.db.execute("UPDATE shared_item SET label='demo'")
        self.db.execute("UPDATE proof_links SET grp='two' WHERE decl=?", (self.ids['A'],))
        self.assertNotIn('proof_shape', search.inspect(self.db, item))
        self.db.execute("UPDATE shared_decl SET name='K.other'")
        self.assertEqual(search.inspect(self.db, item)['state'], 'unresolved')

    def test_expired_withdrawn_pruned_and_project_boundaries(self):
        a = self.share('First', 'one')
        b = self.share('Second', 'two')
        for k in ('withdrawn', 'pruned', 'expires'):
            item = self.share('inactive '+k, 'one')
            self.db.execute(f'UPDATE shared_item SET {k}=1 WHERE id=?', (item,))
            with self.assertRaisesRegex(ValueError, 'active'):
                search.inspect(self.db, item)
        self.assertEqual(search.find(self.db, project='one')['total'], 1)
        self.assertEqual(search.find(self.db, limit=1)['items'][0]['id'], b)
        self.assertEqual(search.find(self.db, offset=1)['items'][0]['id'], a)
        end = search.find(self.db, offset=2)
        self.assertEqual((end['total'], end['items']), (2, []))

    def test_exact_priority_literal_search_and_feedback(self):
        a, b = self.share('A'), self.share('Long title K.entry')
        self.db.execute("UPDATE shared_decl SET name='K.entry_extra' WHERE item=?", (b,))
        self.db.execute("INSERT INTO shared_decl VALUES(?, 'K.test', 2, 'a%b = c', 'lemma', NULL)", (a,))
        self.db.commit()
        feedback.record(self.db, item=b, actor='reader', kind='up')
        feedback.record(self.db, item=b, actor='reader', kind='bad_link', message='check')
        x, y = search.find(self.db, 'K.entry')['items']
        self.assertEqual((x['id'], x['matched_name']), (a, 'K.entry'))
        self.assertEqual((y['feedback']['score'], y['feedback']['open_issues']), (1, 1))
        self.assertEqual(y['state'], 'preview')
        self.assertNotIn('proof_shape', y)
        self.assertNotIn('code', y)
        self.assertEqual(search.find(self.db, '%')['items'][0]['id'], a)
        page = search.inspect(self.db, a, limit=1, offset=1)
        self.assertEqual((page['total'], page['declarations'][0]['name']), (2, 'K.test'))

    def test_utf8_pagination_and_whole_code_hash(self):
        data = b'a'*(search.CODE_PAGE-1)+'∀ x, x = x'.encode()
        a = self.share('unicode', code=data)
        first = search.inspect(self.db, a, include_code=True)
        self.assertTrue(first['code_truncated'])
        self.assertEqual(first['code_sha256'], digest(data))
        second = search.inspect(self.db, a, include_code=True, code_offset=first['next_code_offset'])
        self.assertFalse(second['code_truncated'])
        self.assertEqual((first['code']+second['code']).encode(), data)
        with self.assertRaises(ValueError):
            search.inspect(self.db, a, include_code=True, code_offset=search.CODE_PAGE)
        self.db.execute('UPDATE shared_item SET code=?', (data[:-1],))
        with self.assertRaisesRegex(ValueError, 'checksum'):
            search.inspect(self.db, a, include_code=True)

    def test_input_limits(self):
        for params in (dict(limit=True), dict(limit=101), dict(offset=-1), dict(query='\x00')):
            with self.assertRaises(ValueError):
                search.find(self.db, **params)
        with self.assertRaises(ValueError):
            search.inspect(self.db, '0'*63)


if __name__ == '__main__':
    unittest.main()
