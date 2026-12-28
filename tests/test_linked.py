"""Offline proof-link tests. All manifests and search indexes live in memory."""
from array import array
from contextlib import redirect_stderr, redirect_stdout
from io import BytesIO, StringIO
import json
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from engine import Engine, link_index as ix, protocol
from engine import __main__ as cli
from engine.ingest import put
from engine.linked import Neighborhood
from engine.store import checkpoint, encode, snapshot
from engine.text import shape


class SparseScores(unittest.TestCase):
    def test_directed_split_vote_sinks_and_isolated_vertex(self):
        # 0 -> {1,2}, 1 -> 2, 3 isolated. No votes flow back from the two sinks.
        offsets=array('Q',[0,2,3,3,3])
        dest=array('I',[1,2,2])
        expected=[.15,.15+.85*.075,.15+.85*(.075+.15+.85*.075),.15]
        native=ix.ranks(offsets,dest,4)
        with patch.dict(sys.modules,{'numpy':None}):
            fallback=ix.ranks(offsets,dest,4)
        for scores in (native,fallback):
            self.assertEqual(len(scores),4)
            for actual,want in zip(scores,expected):
                self.assertAlmostEqual(actual,want)
        self.assertEqual(list(ix.ranks(array('Q',[0]),array('I'),0)),[])

    def test_nonstationary_cycle_after_eight_steps_and_large_ids(self):
        # 0 <-> 1 and 2 -> 1. The transient is still visible after eight steps.
        a=b=c=1.
        for _ in range(8):
            a,b,c=.15+.85*b,.15+.85*(a+c),.15
        scores=ix.ranks(array('Q',[0,1,2,3]),array('I',[1,0,1]),3)
        for actual,want in zip(scores,[a,b,c]):
            self.assertAlmostEqual(actual,want)
        ids=[2**40+7,3,2**54+1]
        self.assertEqual(ix.pack(ids),b''.join(i.to_bytes(8,'little') for i in ids))
        self.assertEqual(list(ix.unpack(ix.pack(ids))),ids)


class LinkedSearch(unittest.TestCase):
    def setUp(self):
        self.e=Engine(':memory:')
        self.addCleanup(self.e.close)
        self.db=self.e.db
        self.sid=snapshot(self.db,'fixture','.',branch='main',rev='v1',toolchain='4.37.0',
                          origin='environment',meta={'pins':{'import_groups':{'left':['A','B'],'right':['C']}}})
        self.bodies={}
        for module in 'ABC':
            body=self.db.execute("INSERT INTO body(digest,imports,format) VALUES (?,?,'lean')",
                                 (module,encode(['Base'+module]))).lastrowid
            self.bodies[module]=body
            self.db.execute('INSERT INTO file VALUES(?,?,?,?)',(self.sid,module+'.lean',body,module))

    def add(self,name,*deps,module='A',sig='True',kind='theorem',status='loaded',axioms=()):
        extra=dict(module=module,dependencies=deps,axioms=axioms,conclusion=sig,binders=[{'type':'Premise'}])
        return put(self.db,self.bodies[module],(1,kind,name,sig,'',shape(sig),status,extra))

    def search(self,query,**kwargs):
        return self.e.search(query,label='fixture',**kwargs)

    def related(self,seed='P.root',**kwargs):
        return self.search(seed,mode='related',**kwargs)

    def network(self):
        self.add('P.root','P.step','P.step','P.root','External.lib')
        self.add('P.step','P.base',module='B',sig='Sample n → Result n',axioms=['propext'])
        self.add('P.base',kind='def')
        self.add('P.user','P.root','P.step')
        self.add('P.peer','P.step')
        self.add('P.other')
        self.add('P.text','P.root',status='source')
        return ix.refresh(self.db,self.sid)

    def test_citations_both_directions_and_two_hops(self):
        report=self.network()
        self.assertEqual([report[k] for k in ('nodes','edges','external','self_loops')],[6,5,1,1])
        rows=self.related()
        self.assertTrue(all(r['match']=='dependency_neighbor' and r['status']=='loaded' for r in rows))
        links={r['name']:r['links'] for r in rows}
        # P.user also shares P.step. Its direct citation of P.root takes precedence.
        self.assertEqual({k:v['relation'] for k,v in links.items()},
                         {'P.step':'supplies_seed','P.user':'uses_seed',
                          'P.base':'indirect_supplier','P.peer':'shared_supplier'})
        for k in ('P.base','P.peer'):
            self.assertEqual(links[k]['via'],'P.step')
        self.assertTrue(all(x['scope']=='local' and x['import_group']=='left' and
                            x['seed']=='P.root' and not x['bounded'] for x in links.values()))
        self.assertEqual((links['P.step']['users'],links['P.step']['suppliers']),(3,1))
        self.assertEqual(self.related(limit=1)[0]['name'],'P.step')

    def test_ambiguous_and_foreign_names_never_create_edges(self):
        self.add('P.root','P.dupe','P.same','C.only')
        self.add('P.dupe')
        self.add('P.dupe',module='B')
        a=self.add('P.same',module='A')
        c=self.add('P.same',module='C')
        self.add('C.only','P.same','P.root',module='C')
        report=ix.refresh(self.db,self.sid)
        self.assertEqual([report[k] for k in ('edges','scopes','external','ambiguous')],[2,2,2,1])
        for seed,ident,group in [('P.root',a,'left'),('C.only',c,'right')]:
            row,=self.related(seed)
            self.assertEqual((row['id'],row['links']['import_group']),(ident,group))
            self.assertEqual([r['id'] for r in self.search('same',related_to=seed)],[ident])
        for seed in ('P.dupe','P.same','P.unknown'):
            with self.assertRaisesRegex(ValueError,'unique loaded'):
                self.related(seed)

    def test_same_body_and_revision_in_two_snapshots(self):
        self.network()
        # The exact same P.root ID has no P.step supplier in the second manifest.
        sid=snapshot(self.db,'mirror','.',rev='v1',origin='environment')
        self.db.execute("INSERT INTO file VALUES(?,'A.lean',?,'A')",(sid,self.bodies['A']))
        ix.refresh(self.db,sid)
        mirrored=self.e.search('P.root',label='mirror',mode='related')
        self.assertEqual([r['name'] for r in mirrored],['P.user'])
        self.assertIsNone(mirrored[0]['links']['import_group'])
        self.assertEqual(self.related()[0]['name'],'P.step')
        for label,outgoing in [('fixture',1),('mirror',0)]:
            self.assertEqual(self.e.search('P.root',label=label)[0]['links']['suppliers'],outgoing)

    def test_filters_apply_before_neighbor_limit(self):
        self.network()
        only_step=dict(path='B.lean',imports='BaseB',kind='theorem',status='loaded',depends='P.base',
                       axioms=['propext'],hypothesis='Premise',conclusion='Result',symbol='→',
                       branch='main',toolchain='4.37.0')
        self.assertEqual(self.related(**only_step)[0]['name'],'P.step')
        for k,wrong in dict(path='C',imports='BaseA',kind='def',status='source',depends='P.other',
                            axioms=[],hypothesis='Missing',conclusion='Absent',symbol='↔',
                            branch='legacy',toolchain='4.35.0').items():
            with self.subTest(key=k):
                self.assertEqual(self.related(**{**only_step,k:wrong}),[])
        self.assertEqual(self.related(kind='def',limit=1)[0]['name'],'P.base')
        self.assertEqual(self.search('Sample n → Result n',mode='type',related_to='P.root',
                                     **only_step)[0]['links']['relation'],'supplies_seed')

    def test_text_order_stable_default_uses_authority_then_seed(self):
        self.add('A.hit')
        self.add('Z.hit')
        self.add('P.root','A.hit')
        for i in range(12):
            self.add('Use.n'+str(i),'Z.hit')
        before=self.search('hit',rank='text')
        self.assertEqual([r['name'] for r in before],['A.hit','Z.hit'])
        ix.refresh(self.db,self.sid)
        self.assertEqual(self.search('hit',rank='text'),before)
        linked=self.search('hit')
        self.assertEqual(linked,self.search('hit',rank='linked'))
        self.assertEqual([r['name'] for r in linked],['Z.hit','A.hit'])
        self.assertGreater(linked[0]['links']['pagerank'],linked[1]['links']['pagerank'])
        constrained=self.search('hit',related_to='P.root')
        self.assertEqual([r['links']['relation'] for r in constrained],['supplies_seed','same_group'])
        self.assertEqual(self.search('A.hit',exact=True),self.search('A.hit',exact=True,rank='text'))
        self.assertEqual(self.search('A.hit',related_to='P.root')[0]['match'],'exact_name')

    def assert_unindexed(self):
        self.assertIsNone(self.e.stats()['snapshots'][0]['proof_links'])
        self.assertEqual(self.search('step'),self.search('step',rank='text'))
        self.assertNotIn('links',self.search('P.step')[0])
        for kwargs in (dict(mode='related'),dict(related_to='P.root')):
            with self.assertRaisesRegex(ValueError,'No current proof search index'):
                self.search('P.root',**kwargs)

    def test_absent_index_stale_revision_and_idempotent_backfill(self):
        self.add('P.root','P.step')
        self.add('P.step')
        self.assert_unindexed()
        job=ix.prepare(self.db,self.sid)
        ix.refresh(self.db,self.sid)
        self.db.execute("UPDATE snapshot SET rev='v2'")
        with self.assertRaisesRegex(ValueError,'revision changed'):
            ix.install(self.db,self.sid,job)
        self.assert_unindexed()
        self.db.commit()
        with redirect_stdout(StringIO()),patch.object(ix,'prepare',wraps=ix.prepare) as prepare:
            ix.backfill(self.db)
            ix.backfill(self.db)
            self.assertEqual(prepare.call_count,1)
        self.assertEqual(self.e.stats()['snapshots'][0]['proof_links'],dict(nodes=2,edges=1,scopes=1))
        self.assertEqual(self.related()[0]['rev'],'v2')
        checkpoint(self.db,ix.key(self.sid),dict(ix.status(self.db,self.sid,'v2'),version=ix.VERSION+1))
        self.assert_unindexed()

    def test_overlap_rejected_and_failed_publication_rolls_back(self):
        self.network()
        self.db.commit()
        bad_meta={'pins':{'import_groups':{'one':['A','B'],'two':['B','C']}}}
        with self.assertRaisesRegex(ValueError,'Overlapping'),self.db:
            self.db.execute('UPDATE snapshot SET meta=?',(encode(bad_meta),))
            ix.refresh(self.db,self.sid)
        before=self.related()
        rows=[dict(module='New',name='New.name',line=1,kind='theorem',statement='True',
                   status='loaded',tree=['const','True',[]],dependencies=[])]
        result=dict(toolchain='4.37.0',imports=[],rows=rows,fingerprint='v2')
        def fail_after_install(db,sid,job):
            install(db,sid,job)
            raise RuntimeError('fixture failure')
        install=ix.install
        with patch.object(ix,'install',fail_after_install),self.assertRaisesRegex(RuntimeError,'fixture failure'):
            self.e.environment(result,'fixture')
        self.assertEqual(self.related(),before)
        self.e.environment(result,'fixture')
        self.assertEqual(self.related('New.name'),[])
        self.assertEqual(ix.status(self.db,self.sid,'v2')['nodes'],1)
        self.assertEqual(self.db.execute('SELECT count(*) FROM proof_links').fetchone()[0],1)

    def test_bound_disclosed_for_omitted_bridge_or_second_hop(self):
        for i in range(33):
            self.add('Leaf.n'+str(i))
            self.add('Mid.n'+str(i),'Leaf.n'+str(i))
        self.add('P.root',*('Mid.n'+str(i) for i in range(33)))
        self.add('P.wide',*('Leaf.n'+str(i) for i in range(33)))
        self.add('P.small','P.wide')
        ix.refresh(self.db,self.sid)
        for seed in ['P.root','P.small']:
            with self.subTest(seed=seed):
                rows=self.related(seed,limit=100)
                self.assertEqual(sum(r['links']['relation']=='indirect_supplier' for r in rows),32)
                self.assertTrue(all(r['links']['bounded'] for r in rows))

    def test_high_degree_cap_preserves_untruncated_index(self):
        self.add('P.root')
        for i in range(513):
            self.add('Caller.n'+str(i),'P.root')
        self.assertEqual(ix.refresh(self.db,self.sid)['edges'],513)
        hood=Neighborhood(self.db,'fixture','P.root')
        self.assertEqual(len(hood.candidates),512)
        self.assertTrue(hood.bounded)
        self.assertEqual(self.search('P.root')[0]['links']['users'],513)
        self.assertEqual(self.related('Caller.n0')[0]['name'],'P.root')
        self.assertEqual(len(self.related('Caller.n0')),1)  # hub skipped for shared links

    def test_bad_parameters(self):
        self.network()
        for kwargs in [dict(mode='unknown'),dict(rank='bogus'),dict(mode='related',exact=True),
                       dict(mode='related',related_to='P.root'),dict(rank='text',mode='related'),
                       dict(rank='text',related_to='P.root'),dict(related_to=''),dict(related_to='x'*2049)]:
            with self.subTest(kwargs=kwargs),self.assertRaises(ValueError):
                self.search('P.root',**kwargs)
        with self.assertRaises(ValueError):
            self.e.search('P.root',mode='related')
        with self.assertRaises(ValueError):
            protocol.dispatch(self.e,'search',dict(query='P.root',label='fixture',related_to=1))

    def test_mcp_wire_catalog_search_context_and_error(self):
        self.network()
        calls=[('initialize',{}),('tools/list',{})]
        for name,args in [('search',dict(query='P.root',mode='related')),
                          ('context',dict(query='peer',related_to='P.root',budget=512)),
                          ('search',dict(query='step',rank='text',related_to='P.root'))]:
            calls.append(('tools/call',dict(name=name,arguments=dict(args,label='fixture'))))
        wire=''.join(encode(dict(jsonrpc='2.0',method=m,id=i,params=p))+'\n' for i,(m,p) in enumerate(calls))
        buf=BytesIO()
        with patch.object(sys,'stdin',SimpleNamespace(buffer=BytesIO(wire.encode()))), \
             patch.object(sys,'stdout',SimpleNamespace(buffer=buf)):
            protocol.serve(self.e)
        _,catalog,results,context,error=[json.loads(line)['result'] for line in buf.getvalue().splitlines()]
        props={t['name']:t['inputSchema']['properties'] for t in catalog['tools']}
        for tool in ('search','context'):
            self.assertEqual(set(props[tool]['rank']['enum']),{'linked','text'})
            self.assertIn('related',props[tool]['mode']['enum'])
            self.assertEqual(props[tool]['related_to']['type'],'string')
        self.assertEqual(json.loads(results['content'][0]['text']),self.related())
        peer,=json.loads(context['content'][0]['text'])
        self.assertEqual((peer['relation'],peer['via']),('shared_supplier','P.step'))
        self.assertTrue(error['isError'])

    def test_cli_passes_seed_label_mode_and_rank(self):
        self.network()
        for cmd,args in [('search',['P.root','--mode','related']),
                         ('search',['step','--rank','text']),
                         ('context',['peer','--related-to','P.root','--rank','linked'])]:
            buf=BytesIO()
            with patch.object(sys,'argv',['lean-research',cmd,*args,'--label','fixture']), \
                 patch.object(sys,'stdout',SimpleNamespace(buffer=buf)), \
                 patch.object(cli,'Engine',return_value=self.e),patch.object(self.e,'close'):
                self.assertIsNone(cli.main())
            rows=json.loads(buf.getvalue())
            if cmd=='context':
                self.assertEqual(rows[0]['via'],'P.step')
            elif '--mode' in args:
                self.assertEqual(rows,self.related())
            else:
                self.assertEqual(rows,self.search('step',rank='text'))
        with redirect_stderr(StringIO()),self.assertRaises(SystemExit):
            cli.parser().parse_args(['search','step','--rank','unknown'])
