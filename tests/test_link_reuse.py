"""Publication equivalence against the whole-snapshot ranker, in memory only."""
import sys
import unittest
from unittest.mock import patch

from engine import link_index as ix
from engine.store import checkpoint, connect, encode, snapshot


class LinkReuse(unittest.TestCase):
    def setUp(self):
        self.db = connect(':memory:')
        self.addCleanup(self.db.close)
        # Interleave groups in path order. Declaration IDs follow another order.
        self.files = {
            'D': self.body('D', ('tail', ['common'])),
            'C': self.body('C', ('common', ['base']), ('base', [])),
            'B': self.body('B', ('common', ['other']), ('other', ['common'])),
            'A': self.body('A', ('root', ['common', 'common', 'root', 'other', 'base'])),
            'E': self.body('E'),
        }
        self.groups = {'left': ['A', 'C'], 'right': ['B', 'D'], 'empty': ['E']}
        self.db.commit()

    def body(self, address, *rows):
        body = self.db.execute("INSERT INTO body(digest,format) VALUES(?,'bulk')",
                               (address,)).lastrowid
        self.db.executemany("INSERT INTO decl(body,name,status,extra) VALUES(?,?,'loaded',?)",
                            ((body, name, encode(dict(dependencies=deps))) for name, deps in rows))
        return body

    def publish(self, rev):
        with self.db:
            self.sid = snapshot(self.db, 'fixture', '.', rev=rev, origin='environment',
                                meta=dict(bulk=True, pins=dict(import_groups=self.groups)))
            self.db.execute('DELETE FROM file WHERE snap=?', (self.sid,))
            self.db.executemany('INSERT INTO file VALUES(?,?,?,?)',
                                ((self.sid, m+'.lean', body, m) for m, body in self.files.items()))
            return ix.refresh_bulk(self.db, self.sid)

    def links(self):
        return list(map(tuple, self.db.execute(
            'SELECT * FROM proof_links WHERE snap=? ORDER BY decl', (self.sid,))))

    def assertMatchesFresh(self, rev):
        actual = self.links()
        info = ix.status(self.db, self.sid, rev)
        self.db.execute('SAVEPOINT reference')
        try:
            fresh = ix.refresh(self.db, self.sid)
            self.assertEqual(actual, self.links())
            fresh.pop('elapsed_s')
            info.pop('elapsed_s')
            self.assertEqual(info, fresh)
        finally:
            self.db.execute('ROLLBACK TO reference')
            self.db.execute('RELEASE reference')

    def test_warm_publication_reads_no_declarations_and_writes_no_links(self):
        report = self.publish('cold')
        self.assertEqual((report['nodes'], report['scopes'], report['reused_nodes']), (6, 2, 0))
        self.assertMatchesFresh('cold')
        self.groups['left'].reverse()  # Membership matters, list order does not.
        sql = []
        self.db.set_trace_callback(sql.append)
        try:
            with patch.object(ix, 'ranks', side_effect=AssertionError('recomputed')):
                report = self.publish('warm')
        finally:
            self.db.set_trace_callback(None)
        self.assertEqual((report['reused_nodes'], report['reused_scopes']), (6, 2))
        self.assertFalse(any('FROM decl' in q or 'JOIN decl' in q or
                             q.startswith(('INSERT INTO proof_links', 'DELETE FROM proof_links'))
                             for q in sql))
        self.assertMatchesFresh('warm')

    def test_duplicate_and_removed_group_recompute_only_affected_scope(self):
        self.publish('v1')
        self.files['C'] = self.body('replacement', ('common', []), ('common', []))
        with patch.object(ix, 'ranks', wraps=ix.ranks) as rank:
            report = self.publish('v2')
        self.assertEqual([c.args[2] for c in rank.call_args_list], [3])
        self.assertEqual((report['reused_nodes'], report['ambiguous'], report['self_loops'],
                          report['external']), (3, 1, 1, 2))
        self.assertMatchesFresh('v2')
        for module in self.groups.pop('left'):
            del self.files[module]
        with patch.object(ix, 'ranks', side_effect=AssertionError('recomputed')):
            report = self.publish('v3')
        self.assertEqual((report['nodes'], report['reused_nodes'], report['ambiguous']), (3, 3, 0))
        self.assertMatchesFresh('v3')

    def test_repartition_and_same_names_in_fresh_body_invalidate_links(self):
        self.publish('v1')
        self.files['D'] = self.body('new-id', ('tail', ['common']))
        self.assertEqual(self.publish('v2')['reused_scopes'], 1)
        self.assertMatchesFresh('v2')
        self.groups = {'left': ['A', 'D'], 'right': ['C', 'B'], 'empty': ['E']}
        self.assertEqual(self.publish('v3')['reused_scopes'], 0)
        self.assertMatchesFresh('v3')
        self.groups = {}
        self.assertEqual(self.publish('v4')['reused_scopes'], 0)
        self.assertMatchesFresh('v4')
        self.assertEqual(self.publish('v5')['reused_nodes'], 6)
        self.assertMatchesFresh('v5')

    def test_failed_swap_restores_checkpoint_and_rows(self):
        self.publish('before')
        before = self.links()
        info = checkpoint(self.db, ix.key(self.sid))
        orig = self.files['D']
        self.files['D'] = self.body('broken', ('new', []))
        with patch.object(ix, 'ranks', side_effect=RuntimeError('broken')), \
                self.assertRaisesRegex(RuntimeError, 'broken'):
            self.publish('failed')
        self.assertEqual(before, self.links())
        self.assertEqual(info, ix.status(self.db, self.sid, 'before'))
        self.files['D'] = orig
        self.groups['left'].append('D')
        with self.assertRaisesRegex(ValueError, 'Overlapping'):
            self.publish('overlap')
        self.groups['left'].remove('D')
        self.assertEqual(self.publish('after')['reused_nodes'], 6)
        self.assertMatchesFresh('after')

    def test_legacy_refresh_missing_rows_and_stale_checkpoint(self):
        self.publish('v1')
        with self.db:
            ix.refresh(self.db, self.sid)
        self.assertEqual(self.publish('v2')['reused_nodes'], 0)
        self.db.execute("DELETE FROM proof_links WHERE grp='left'")
        self.assertEqual(self.publish('v3')['reused_nodes'], 0)
        self.assertMatchesFresh('v3')
        info = ix.status(self.db, self.sid, 'v3')
        checkpoint(self.db, ix.key(self.sid), dict(info, version=ix.VERSION+1))
        self.assertEqual(self.publish('v4')['reused_nodes'], 0)
        self.assertMatchesFresh('v4')
        group_key = ix.key(self.sid)+':groups'
        cache = checkpoint(self.db, group_key)
        del cache['groups']['left']['external']
        checkpoint(self.db, group_key, cache)
        self.assertEqual(self.publish('v5')['reused_nodes'], 0)
        self.assertMatchesFresh('v5')

    def test_rank_backend_and_file_order_are_pinned(self):
        self.publish('v1')
        with self.db:
            self.db.execute("UPDATE file SET path='Z.lean' WHERE marker='A'")
            self.assertEqual(ix.refresh_bulk(self.db, self.sid)['reused_scopes'], 1)
        self.assertMatchesFresh('v1')
        with patch.object(ix, 'VERSION', ix.VERSION+1):
            self.assertEqual(self.publish('v2')['reused_nodes'], 0)
            self.assertMatchesFresh('v2')
        self.publish('v3')
        if sys.modules.get('numpy') is not None:
            with patch.dict(sys.modules, {'numpy': None}):
                self.assertEqual(self.publish('v4')['reused_nodes'], 0)
                self.assertMatchesFresh('v4')

    def test_python_ranker_and_all_empty(self):
        with patch.dict(sys.modules, {'numpy': None}):
            self.publish('v1')
            self.assertEqual(self.publish('v2')['reused_nodes'], 6)
            self.assertMatchesFresh('v2')
            self.files = {'E': self.files['E']}
            self.groups = {}
            self.assertEqual(self.publish('empty')['nodes'], 0)
            self.assertMatchesFresh('empty')
