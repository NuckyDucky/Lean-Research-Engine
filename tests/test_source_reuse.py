"""Offline source-only lexical cache tests. No Lean worker or repository inputs."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from engine import Engine, ingest, text
from engine.store import checkpoint


SOURCE = """import Before
namespace Test
/-- ΩmegaFilter usage -/
theorem myProof (n : Nat) : n = n := by sorry
def simpleName := 2
end Test
"""


class SourceReuse(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/'test.db'
        self.open_db()

    def open_db(self):
        self.engine = Engine(self.path)
        self.addCleanup(self.engine.close)
        self.db = self.engine.db

    def scan(self, data=SOURCE, label='src-test', rev='r1', origin='project', callback=None):
        rows = [('A.lean', data.encode(), rev)]
        return self.engine._scan(rows, '.', label, '', rev, 'test', origin, callback)['source_reuse']

    def test_persists_across_projects_rechecks_evidence_and_fts(self):
        cold = self.scan()
        self.assertEqual((cold['indexed_declarations'], cold['cache_misses']), (2, 2))
        self.assertEqual(checkpoint(self.db, 'source-reuse:src-test'), cold)
        self.engine.close()
        self.open_db()
        changed = '\n'+SOURCE.replace('Before', 'After').replace('sorry', 'exact rfl')
        with patch.object(ingest, 'words', side_effect=AssertionError('retokenized')), \
                patch.object(ingest, 'shape', side_effect=AssertionError('reshaped')), \
                patch.object(text, 'shape', side_effect=AssertionError('reshaped')):
            hot = self.scan(changed, label='src-next', rev='r2')
        self.assertEqual((hot['cache_hits'], hot['cache_misses'], hot['reused_bodies']), (2, 0, 0))
        self.assertEqual(checkpoint(self.db, 'source-reuse:src-next'), hot)
        self.assertEqual(checkpoint(self.db, 'source-reuse:src-test'), cold)
        old, = self.engine.search('usage', label='src-test', imports='Before')
        new, = self.engine.search('usage', label='src-next', imports='After')
        self.assertNotEqual(new['id'], old['id'])
        self.assertEqual(self.engine.search('usage', label='src-next', imports='Before'), [])
        self.assertEqual(self.engine.get(old['id'])['extra']['holes'], ['sorry'])
        _, records = text.parse(changed.encode())
        rows = self.db.execute("""SELECT d.line,d.kind,d.name,d.statement,d.doc,d.shape,d.status,d.extra
            FROM snapshot s JOIN file f ON f.snap=s.id JOIN decl d ON d.body=f.body
            WHERE s.label='src-next' ORDER BY d.id""")
        self.assertEqual([(*r[:-1], json.loads(r[-1])) for r in rows], records)

    def test_whole_body_and_duplicate_files_accounted_once(self):
        rows = [('A.lean', SOURCE.encode(), 'a'), ('B.lean', SOURCE.encode(), 'b'),
                ('C.lean', b'-- nothing', 'c')]
        for n in (0, 2):
            info = self.engine._scan(rows, '.', 'zip', '', '', '', 'zip')
            stats = info['source_reuse']
            self.assertEqual(info['declarations'], 2)
            self.assertEqual((stats['reused_bodies'], stats['reused_declarations']), (n, n))
            self.assertEqual(stats['indexed_declarations'], 2-n)
            self.assertFalse(checkpoint(self.db, 'source-reuse:zip'))
        empty = self.engine._scan([], '.', 'empty', '', 'rev', '', 'project')
        self.assertEqual(empty['source_reuse']['reused_declarations'], 0)

    def test_exact_fields_version_and_unicode(self):
        self.scan()
        for i, (old, new) in enumerate([('myProof', 'different'), ('Nat', 'Int'),
                                        ('usage', 'guide'), ('Test', 'Another')]):
            stats = self.scan(SOURCE.replace(old, new), rev=str(i))
            self.assertEqual(stats['cache_misses'], 2 if old == 'Test' else 1)
        with patch.object(ingest, 'SOURCE_LEX_VERSION', 123):
            self.assertEqual(self.scan('\n'+SOURCE)['cache_misses'], 2)
        with patch.object(ingest.unicodedata, 'unidata_version', 'fixture'):
            self.assertEqual(self.scan('\n\n'+SOURCE)['cache_misses'], 2)

    def test_swapped_or_corrupt_payloads_never_supply_terms_or_shapes(self):
        self.scan()
        (a, one), (b, two) = self.db.execute('SELECT slot,payload FROM source_lex')
        self.db.executemany('UPDATE source_lex SET payload=? WHERE slot=?', [(two, a), (one, b)])
        repaired = self.scan('\n'+SOURCE, rev='r2')
        self.assertEqual((repaired['cache_repairs'], repaired['cache_hits']), (2, 0))
        self.assertEqual(self.engine.search('usage', label='src-test')[0]['name'], 'Test.myProof')
        self.db.execute("UPDATE source_lex SET payload=x'FF'")
        self.assertEqual(self.scan('\n\n'+SOURCE, rev='r3')['cache_repairs'], 2)
        self.assertEqual(self.scan('\n\n\n'+SOURCE, rev='r4')['cache_hits'], 2)

    def test_expiry_and_large_inputs_preserve_search(self):
        with patch.object(ingest, 'SOURCE_LEX_LIMIT', 1):
            self.scan()
            self.assertEqual(self.db.execute('SELECT count(*) FROM source_lex').fetchone()[0], 1)
        with patch.object(ingest, 'SOURCE_LEX_BYTES', 8):
            stats = self.scan(SOURCE.replace('Test', 'Changed'), rev='r2')
            self.assertEqual(stats['cache_skipped'], 2)
            self.assertEqual(self.engine.search('usage', label='src-test')[0]['name'], 'Changed.myProof')

    def test_revision_and_counts_publish_atomically(self):
        before = self.scan()
        def reject(db, count):
            self.assertEqual(count, 2)
            self.assertEqual(checkpoint(db, 'source-reuse:src-test')['rev'], 'failed')
            raise ValueError('cancelled')
        with self.assertRaisesRegex(ValueError, 'cancelled'):
            self.scan(SOURCE.replace('myProof', 'updated'), rev='failed', callback=reject)
        self.assertEqual(checkpoint(self.db, 'source-reuse:src-test'), before)
        self.assertEqual(self.db.execute("SELECT rev FROM snapshot WHERE label='src-test'").fetchone()[0], 'r1')
        self.assertFalse(self.engine.search('updated', label='src-test'))
