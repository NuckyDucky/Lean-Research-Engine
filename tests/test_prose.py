"""Prose retrieval stays heuristic and independent of Lean validation."""
from pathlib import Path
import tempfile
import unittest

from engine import Engine
from engine.prose import plan, variants
from engine.ranking import SYNONYMS, tokens


class ProseTests(unittest.TestCase):
    def test_english_inflections(self):
        for word,base in [('passing','pass'),('cofinality','cofinal'),('measures','measure'),
                          ('rotating','rotate'),('equivalence','iff')]:
            self.assertIn(base,variants(word,SYNONYMS))
        self.assertNotIn('mas',variants('mass',SYNONYMS))

    def test_formulas_and_names(self):
        for q in ['a ≤ x → x ≤ b','map_add_mul','Surface.Path.Reading',
                  'primePowerCount tends to infinity']:
            self.assertIsNone(plan(q,tokens(q),SYNONYMS))

    def test_late_target_and_filters(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)
            (path/'Distractors.lean').write_text("".join(
                f"theorem area_{i} : True := by trivial\n" for i in range(150)),encoding='utf8')
            (path/'Answer.lean').write_text(
                "theorem rotate_area_iff : True := by trivial\n",encoding='utf8')
            engine=Engine(path/'fixture.db')
            try:
                for label in ('Distractors','Answer'):
                    engine.index(path,label=label,paths=[path/(label+'.lean')])
                q='equivalence for rotating areas'
                row=engine.search(q)[0]
                self.assertEqual(row['name'],'rotate_area_iff')
                self.assertEqual(row['match'],'heuristic')
                self.assertTrue(all(r['label']=='Distractors' for r in
                                    engine.search(q,label='Distractors')))
                self.assertEqual(engine.search(q,exact=True),[])
            finally:
                engine.close()
