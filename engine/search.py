"""Staged search. Only Lean worker results can establish proof application."""
import json
import re
from .convenience import _Pinned
from .text import words,shape
from .structural import structural
from .store import encode
from .ranking import retrieve,ranker

PROJECTION="""d.id,d.name,d.line,d.kind,d.statement,d.status,f.path,s.label,s.branch,s.rev,s.toolchain,s.origin"""
JOIN=" FROM decl d JOIN file f ON d.body=f.body JOIN snapshot s ON s.id=f.snap "
def summary(row,max_chars=360):
    r=dict(row)
    for k in ['extra','doc','imports','short','shape','marker','digest','root','body','meta','origins']:
        r.pop(k,None)
    if len(r['statement'])>max_chars:r['statement']=r['statement'][:max_chars-1]+'…'
    return r

class Search:
    def _origin_hint(self,r):
        """An enclosing declaration is a possible navigation aid, never an exact span."""
        if r['status']!='loaded' or r['line']:return
        name=r['name']
        parents=[]
        while '.' in name and len(parents)<12:
            name=name.rsplit('.',1)[0]
            parents.append(name)
        if not parents:return
        rows=self.db.execute("""SELECT name,line,kind FROM decl
          WHERE body=(SELECT body FROM decl WHERE id=?) AND line>0 AND name IN ("""
          +','.join('?'*len(parents))+') ORDER BY length(name) DESC LIMIT 1',
          (r['id'],*parents)).fetchone()
        if rows:
            r['source_hint']=dict(rows,basis='same_module_name_prefix')

    def get(self,ident,label=None,pretty=False,compact=False):
        if pretty and compact:raise ValueError('Choose either live pretty inspection or a compact indexed preview')
        if isinstance(ident,_Pinned):
            if label is not None and label!=ident.label:raise ValueError('Conflicting snapshot labels')
            label=ident.label
            ident=int(ident)
        args=[ident]
        where=" WHERE d.id=?"
        if label:
            where+=' AND s.label=?'
            args.append(label)
        row=self.db.execute("SELECT "+PROJECTION+",d.extra,d.doc,d.shape,b.imports,b.digest,s.root,s.meta"+JOIN+
            " JOIN body b ON b.id=d.body"+where+" ORDER BY s.stamp DESC LIMIT 1",args).fetchone()
        if not row:raise ValueError('Unknown or inactive declaration')
        r=dict(row)
        for k in ('extra','imports','meta'):r[k]=json.loads(r[k] or ('[]' if k=='imports' else '{}'))
        if compact:
            # A large type can use DAG storage. Keep shared subexpressions folded.
            x=r['extra']
            brief=summary(r,520)
            brief.update(compact=True,statement_truncated=len(r['statement'])>520,
                         module=x.get('module'),axioms=x.get('axioms'),
                         axiom_source=x.get('axiom_source') or ('export' if 'axioms' in x else None),
                         tree_storage='dag' if x.get('tree_dag') else 'tree' if r['shape'] and r['status']=='loaded' else None,
                         binder_count=len(x['binders']) if 'binders' in x else None,
                         direct_count=len(x['dependencies']) if 'dependencies' in x else None,
                         type_symbols=[v[:120] for v in (x.get('type_dependencies') or [])[:10]])
            if r['status']=='loaded':
                brief.update(evidence='direct_environment',replayed=False)
            if r['meta'].get('pins',{}).get('project'):
                brief.update(project=r['meta']['pins']['project'],profile=r['label'],
                             import_statement='import '+x['module'])
                for group,members in r['meta']['pins'].get('import_groups',{}).items():
                    if x['module'] in members:brief['import_group']=group
            return brief
        if r['extra'].get('bulk'):
            from .bulk import tree_at
            r['extra'].update({k:r[k] for k in ('name','kind','statement','doc','status')})
            r['extra']['tree']=tree_at(self.db,ident)
        r['origins']=[dict(x) for x in self.db.execute("""SELECT s.label,s.branch,s.rev,f.path,s.toolchain
                  FROM decl d JOIN file f ON f.body=d.body JOIN snapshot s ON s.id=f.snap
                  WHERE d.id=? ORDER BY s.stamp DESC LIMIT 40""",(ident,))]
        self._origin_hint(r)
        if not pretty:return r
        if r['status']!='loaded' or not r['extra'].get('tree'):
            raise ValueError('Pretty inspection requires an indexed, expanded environment type')
        from .lean import run
        cfg=self._select_profile(self.config,r['label'] if r['label'] in self.config.get('profiles',{}) else None,[r['name']])
        if not cfg:raise ValueError('Use the config for this trusted environment')
        result=run(cfg,dict(action='extract',names=[r['name']]))
        live,=result['rows']
        if (live.get('status')!='loaded' or live['name']!=r['name'] or live['module']!=r['extra']['module']
                or live['tree']!=r['extra']['tree']):
            raise ValueError('The selected module and type were not reproduced by the current profile')
        compact={k:r[k] for k in ('id','label','rev','path','line','toolchain','name','status','kind')}
        compact.update({k:live[k] for k in ('statement','binders','conclusion','axioms','allowed','module')})
        compact.update(cached=result['cached'],fingerprint=result['fingerprint'],imports=result['imports'],
                       type_matches=True,dependencies_match=set(live['dependencies'])==set(r['extra']['dependencies']))
        return compact

    def search(self,query,limit=5,*,label=None,branch=None,toolchain=None,kind=None,status=None,
               imports=None,axioms=None,depends=None,hypothesis=None,conclusion=None,
               exact=False,symbol=None,path=None,mode='text',rank='linked',related_to=None):
        q=query.strip()
        if not q or len(q)>12000 or not 1<=limit<=100:raise ValueError("Query length 1..12000, limit 1..100")
        db=self.db
        if mode not in ('text','type','related') or rank not in ('text','linked'):
            raise ValueError('Use mode text, type or related and rank linked or text')
        neighbors=mode=='related'
        if (neighbors and (exact or related_to is not None)) or (rank=='text' and (neighbors or related_to is not None)):
            raise ValueError('Use linked ranking with one seed. Related discovery cannot be exact.')
        seed=None
        if neighbors or related_to is not None:
            from .linked import Neighborhood
            seed=Neighborhood(db,label,q if neighbors else related_to)
        filters=[(k+'=?',v) for k,v in [('s.label',label),('s.branch',branch),('s.toolchain',toolchain),
                                         ('d.kind',kind),('d.status',status)] if v]
        if path:filters.append(('instr(f.path,?)>0',str(path)))
        if imports:
            filters.append(('EXISTS (SELECT 1 FROM body b,json_each(b.imports) j WHERE b.id=d.body AND j.value=?)',imports))
        if axioms is not None:
            effective="""coalesce(json_extract(d.extra,'$.axioms'),(SELECT json_extract(a.value,'$.axioms')
               FROM state a WHERE a.key='computed-axioms:'||s.rev||':'||d.id AND s.origin='environment'
                 AND s.label LIKE 'lib-%' AND json_extract(a.value,'$.name')=d.name
                 AND json_extract(a.value,'$.module')=f.marker))"""
            filters.append((f"json_type({effective})='array' AND NOT EXISTS (SELECT 1 FROM json_each({effective}) WHERE value NOT IN (SELECT value FROM json_each(?)))",encode(axioms)))
        if depends:
            # With an exact name, byname already yields the handful of rows
            # to inspect. Avoid materializing every Eq-dependent declaration.
            if not exact and label and db.execute("SELECT 1 FROM snapshot WHERE label=? AND json_extract(meta,'$.bulk')=1",
                                    (label,)).fetchone():
                from .bulk import ref
                filters.append(("d.id IN (SELECT rowid FROM bulk_refs WHERE bulk_refs MATCH ?)",
                                "deps : "+ref(depends)))
            filters.append(("EXISTS (SELECT 1 FROM json_each(d.extra,'$.dependencies') WHERE value=?)",depends))
        if hypothesis:
            filters.append(("EXISTS (SELECT 1 FROM json_each(d.extra,'$.binders') WHERE instr(json_extract(value,'$.type'),?)>0)",hypothesis))
        if conclusion:filters.append(("instr(json_extract(d.extra,'$.conclusion'),?)>0",conclusion))
        if symbol:filters.append(("instr(d.statement,?)>0",symbol))
        args=[v for k,v in filters]
        tail=''.join(' AND '+k for k,v in filters)
        def select(condition,params):
            return db.execute("SELECT "+PROJECTION+",d.doc,d.shape"+JOIN+" WHERE ("+condition+")"+tail+
                " ORDER BY s.stamp DESC,d.id LIMIT ?",[*params,*args,max(300,limit*12)]).fetchall()
        if neighbors:
            rows=[]
            for start in range(0,len(seed.candidates),100):
                part=seed.candidates[start:start+100]
                rows+=select('d.id IN ('+','.join('?'*len(part))+')',part)
        else:rows=select("d.name=?",(q,))
        if not neighbors and '.' not in q and not exact:
            rows+=select("d.short=? AND d.name<>d.short",(q,))
            if seed and len(rows)>=300:
                for start in range(0,len(seed.candidates),100):
                    part=seed.candidates[start:start+100]
                    rows+=select('d.short=? AND d.id IN ('+','.join('?'*len(part))+')',[q,*part])
        fp=shape(q) if mode=='type' else None
        if fp:rows+=select("d.shape=?",(fp,))
        scores={}
        if not neighbors and not exact and (not rows or mode=='type' or not re.fullmatch(r"[\w'.]+",q)):
            bounds=None
            if label and rank=='linked':
                from .linked import search_bounds
                bounds=search_bounds(db,label)
            ids,scores=retrieve(db,q,max(100,limit*12),filters,bounds)
            # Keep each group below the joined-row cap, even on heavily mirrored branches.
            for i in range(0,len(ids),100):
                chunk=ids[i:i+100]
                rows+=select('d.id IN ('+','.join('?'*len(chunk))+')',chunk)
            if not rows and (symbol or not words(q)):
                rows=select("instr(d.statement,?)>0",(symbol or q,))
        out=[]
        seen=set()
        linked=rank=='linked'
        rank=ranker(q,fp,scores)
        # On an explicit name, avoid letting extra prose in a historic receipt
        # outrank a matching environment entry. Keep all snapshot filters intact.
        if exact:
            from .ranking import WEIGHT
            order=lambda r:(-WEIGHT.get(r['status'],0),rank(r))
        else:order=rank
        details={}
        if linked and (seed or (not exact and any(row['status']=='loaded' for row in rows))):
            from .linked import rerank
            ordered,details=rerank(db,rows,rank,label,seed,neighbors,q)
        else:ordered=sorted(rows,key=order)
        if not exact and not label and not branch:
            # Show one version per full name before using spare slots for variants.
            first={}
            for row in ordered:first.setdefault(row['name'],row)
            ordered=list(first.values())+ordered
        for r in ordered:
            key=(r['name'],r['statement'])
            if key in seen:continue
            seen.add(key)
            hit=summary(r)
            hit['match']='exact_name' if r['name']==q else 'source_shape' if fp and r['shape']==fp else 'heuristic'
            detail=details.get((r['label'],r['rev'],r['id']))
            if detail:hit['links']=detail
            if neighbors:hit['match']='dependency_neighbor'
            self._origin_hint(hit)
            out.append(hit)
            if len(out)==limit:break
        return out

    def tree(self,pattern,sub=False,limit=10,label=None):
        return [summary(self.get(i,label)) for i in structural(self.db,pattern,sub,limit,label)]

    def equivalents(self,ident,limit=10):
        r=self.get(ident)
        if not r['shape']:return []
        out=[]
        for x in self.db.execute('SELECT '+PROJECTION+JOIN+" WHERE d.shape=? AND d.id<>? LIMIT ?",
                                 (r['shape'],ident,limit)):
            hit=summary(x)
            hit['match']='same_normalized_tree' if r['status']==x['status']=='loaded' else 'source_shape'
            out.append(hit)
        return out
