"""Offline discovery with a disposable SQLite index. No proof jobs."""
import json
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from engine import Engine
from engine.__main__ import parser
from engine.protocol import catalog, dispatch
from engine.store import encode


def cli(*args, stdin=''):
    return subprocess.run([sys.executable, '-B', '-X', 'utf8', '-m', 'engine', *args],
                          cwd=Path(__file__).resolve().parents[1], input=stdin, capture_output=True,
                          encoding='utf-8', timeout=20, check=True).stdout


class GuideTests(unittest.TestCase):
    def test_all_topics_and_examples_match_parser(self):
        tools = {t['name']: t for t in catalog()}
        self.assertEqual(len(tools), 11)
        topics = tools['stats']['inputSchema']['properties']['guide']['enum']
        self.assertTrue(set(tools) <= set(topics))
        command = parser()
        for topic in topics:
            with self.subTest(topic=topic):
                page = dispatch(None, 'stats', {'guide': topic})
                self.assertEqual(page['topic'], topic)
                self.assertLess(len(encode(page).encode()), 6000)
                if topic in tools:
                    self.assertEqual(page['tool'], tools[topic])
                    self.assertIn(topic, [x['mcp']['name'] for x in page['examples']])
                for example in page.get('examples', []):
                    # Preserve doubled PowerShell apostrophes inside single quotes.
                    words = shlex.split(example['powershell'].replace("''", '\x00'))
                    self.assertEqual(words[:2], ['&', './research.ps1'])
                    args = vars(command.parse_args([w.replace('\x00', "'") for w in words[2:]]))
                    args.pop('db')
                    args.pop('config')
                    self.assertEqual(dict(name=args.pop('command'), arguments=args), example['mcp'])

    def test_offline_cli(self):
        with TemporaryDirectory() as tmp:
            db = Path(tmp) / 'none.db'
            files = ('--db', str(db), '--config', str(db.with_suffix('.json')))
            self.assertIn('guide tools', cli('--help'))
            self.assertEqual(json.loads(cli(*files, 'guide')), dispatch(None, 'stats', {'guide': 'start'}))
            self.assertEqual(cli(*files, 'guide', 'audit'), cli(*files, 'stats', '--guide', 'audit'))
            self.assertFalse(db.exists())

    def test_no_wakes_or_waits(self):
        class NoAccess:
            def __getattr__(self, name):
                raise AssertionError(name)
        for bad in [None, '', ['links'], 'unknown', 4, 'x' * 50000]:
            with self.assertRaisesRegex(ValueError, 'guide topic'):
                dispatch(NoAccess(), 'stats', dict(guide=bad))
        for extra in [dict(wait_seconds=30), dict(project='*'), dict(unexpected=True)]:
            with self.assertRaisesRegex(ValueError, 'alone'):
                dispatch(NoAccess(), 'stats', dict(guide='start', **extra))
        self.assertIn('module_trace', encode(dispatch(NoAccess(), 'stats', dict(guide='audit'))))

    def test_stats_hints_and_python(self):
        engine = Engine(':memory:')
        self.addCleanup(engine.close)
        self.assertIn('start', engine.stats()['guide'])
        self.assertEqual(engine.stats(guide='links'), dispatch(engine, 'stats', dict(guide='links')))
    def test_stdio(self):
        with TemporaryDirectory() as tmp:
            db = Path(tmp) / 'example.db'
            Engine(db).close()
            args = dict(guide='audit')
            calls = [('initialize', {}), ('tools/list', {}), ('tools/call', dict(name='stats', arguments=args))]
            stdin = ''.join(encode(dict(jsonrpc='2.0', id=i, method=k, params=p)) + '\n'
                            for i, (k, p) in enumerate(calls))
            replies = [json.loads(line)['result'] for line in cli('--db', str(db), 'serve', stdin=stdin).splitlines()]
            self.assertEqual(replies[1]['tools'], catalog())
            self.assertFalse(replies[2]['isError'])
            self.assertEqual(json.loads(replies[2]['content'][0]['text']), dispatch(None, 'stats', args))
