"""Agent workflows. Search candidates and checked applications are different objects."""
from collections import defaultdict
import re
from .store import encode
from .search import summary
from .audit import warnings

def split_statement(row):
    x=row['extra']
    if 'binders' in x:
        return [b['type'] for b in x['binders'] if b.get('prop',True)],x.get('conclusion',''),(
            'environment' if all('prop' in b for b in x['binders']) and not x.get('tree_omitted') else 'raw_telescope')
    text=row['statement'].strip()
    groups=[]
    # Heuristic only. Include types and instances since syntax does not establish Prop.
    while text and text[0] in '({[⦃':
        closer={'(':')','[':']','{':'}','⦃':'⦄'}[text[0]]
        level=0
        for i,c in enumerate(text):
            if c==text[0]:level+=1
            if c==closer:level-=1
            if level==0:break
        if level:break
        groups.append(text[1:i].split(':',1)[-1].strip())
        text=text[i+1:].strip()
    return groups,text.lstrip(': '),'source_syntax'

def make_graph(target,rows):
    nodes=[dict(id='goal',text=target,kind='target')]
    edges=[]
    obligations=defaultdict(list)
    closed=[]
    for i,r in enumerate(rows):
        k=f'candidate:{i}'
        accepted=(r['status']=='kernel_checked' and r.get('allowed') and not r.get('uses_target_directly')
                  and (not target.startswith('@') or r.get('uses_target') is False)
                  and r['name']!=target.removeprefix('@'))
        if accepted:closed.append(r['name'])
        nodes.append(dict(id=k,text=r['name'],kind=r['status']))
        edges.append(dict(source=k,target='goal',relation='checked_application' if accepted else 'candidate'))
        def link(parent,steps):
            for j,step in enumerate(steps):
                node=f'{parent}:supplied:{j}'
                nodes.append(dict(id=node,text=step['goal'],via=step['via'],kind='supplied'))
                edges.append(dict(source=node,target=parent,relation='supplies'))
                link(node,step.get('children',[]))
        link(k,r.get('resolved',[]))
        for j,h in enumerate(r.get('obligations',[])):
            # Equal pretty-printed subgoals may still have different local contexts.
            node=f'{k}:goal:{j}'
            nodes.append(dict(id=node,text=h,kind='unresolved'))
            edges.append(dict(source=node,target=k,relation='requires'))
            obligations[h].append(node)
    return dict(nodes=nodes,edges=edges,checked_applications=closed,
                recurring_text=[dict(text=h,occurrences=ns) for h,ns in obligations.items() if len(ns)>1],
                note='Applications are relative to imports. Repeated text suggests convergence. No independence or necessity follows.')

class Research:
    def context(self,query,budget=None,limit=8,tokens=None,**filters):
        """Limit compact JSON. Token counts exclude the MCP envelope and prompt."""
        if tokens is not None:
            from .tokens import count
            if type(tokens) is not int or not 1<=tokens<=50000:
                raise ValueError("tokens must be 1..50000")
        if budget is None:budget=100000 if tokens is not None else 600
        if type(budget) is not int or not 32<=budget<=100000:
            raise ValueError("Budget must be 32..100000")
        out=[]
        def fits(x):
            text=encode(out+[x])
            return len(text.encode())<=budget and (tokens is None or count(text)<=tokens)
        for r in self.search(query,limit,**filters):
            x={k:r[k] for k in ('id','name','status','label','path','line','statement')}
            if 'source_hint' in r:x['source_hint']=r['source_hint']
            if 'relation' in r.get('links',{}):
                link=r['links']
                x['relation']=link['relation']
                if 'via' in link:x['via']=link['via']
            if not fits(x):
                if out:break
                s=x['statement']
                low,high=0,len(s)
                while low<high:
                    mid=(low+high+1)//2
                    x['statement']=s[:mid]+'…'
                    if fits(x):low=mid
                    else:high=mid-1
                x['statement']=s[:low]+'…'
                if not fits(x):break
            out.append(x)
        return out

    def _select_profile(self,cfg,profile,names):
        """Use only operator-approved libraries and explicitly listed module names."""
        if not profile:return cfg
        active=cfg.get('profiles',{}).get(profile)
        if not active:raise ValueError('Unknown trusted proof profile. Check stats.')
        allow_terms=cfg.get('allow_terms',True)
        cfg=dict(cfg,**active)
        cfg['allow_terms']=allow_terms and cfg.get('allow_terms',True)
        if 'allowed_modules' in active:
            allowed=set(active['allowed_modules'])
            modules=[]
            for name in names:
                owners=[r[0] for r in self.db.execute("""SELECT DISTINCT f.marker FROM decl d JOIN file f ON f.body=d.body
                    JOIN snapshot s ON s.id=f.snap WHERE d.name=? AND s.label=?
                    AND d.status='loaded' ORDER BY f.marker""",(name,profile)) if r[0] in allowed]
                if len(owners)>1 and active.get('import_groups'):
                    raise ValueError('Ambiguous declaration owner in a split profile: '+name)
                if owners and owners[0] not in modules:modules.append(owners[0])
            if not modules:raise ValueError('No indexed declaration in requested trusted profile')
            if len(modules)>24:raise ValueError('Narrow the request to at most 24 direct imports')
            groups=active.get('import_groups')
            if groups:
                selected=[g for g,members in groups.items() if set(modules)<=set(members)]
                if not selected:
                    raise ValueError('These declarations were loaded in separate Lean environments. Select a compatible import group.')
                if len(selected)!=1:
                    raise ValueError('Ambiguous import group for these declarations')
                group_libs=active.get('group_libs',{})
                if selected[0] in group_libs:
                    cfg['lib']=group_libs[selected[0]]
            cfg['imports']=modules
            cfg.setdefault('trace_budget',400000)
            cfg.setdefault('timeout',300)
        return cfg

    def resolve(self,target,names=None,limit=10,config=None,suppliers=None,decide=False,
                expand=False,rounds=1,profile=None):
        from .lean import run
        cfg=dict(self.config if config is None else config)
        if not cfg:raise ValueError("Configure a trusted Lean environment first")
        if type(rounds) is not int or not 1<=rounds<=4:raise ValueError('rounds must be 1..4')
        if not names:
            text=target
            candidates=[]
            if target.startswith('@'):
                rows=self.search(target[1:],limit=1,exact=True)
                if rows:
                    ident=rows[0]['id']
                    text=self.get(ident)['statement'] or target[1:]
                    candidates=self.equivalents(ident,limit)
            if len(text)>12000:text=text[:5999]+' '+text[-6000:]
            candidates+=self.search(text,limit=min(100,limit*3),mode='type')
            names=list(dict.fromkeys(x['name'] for x in candidates if x['name']!=target.removeprefix('@')
                       and x['kind'] in ('theorem','lemma','axiom')))[:limit]
        if not names:raise ValueError('No candidate retrieved. Supply explicit names to check other possibilities.')
        if len(names)>100:raise ValueError('Too many candidates')
        cfg0=cfg
        base_names=[target.removeprefix('@')]+names
        cfg=self._select_profile(cfg0,profile,base_names+(suppliers or []))
        request=dict(action='resolve',target=target,names=names,suppliers=suppliers or [],
                     decide=decide and not expand,rounds=1 if expand else rounds)
        res=run(cfg,request)
        if expand:
            first=res
            selected={}
            passes=[]
            for depth in range(1,rounds+1):
                selected_now={}
                for row in res['rows']:
                    for goal in row.get('obligations',[])+row.get('frontier',[]):
                        if goal in selected or len(selected)>=12 or len(goal)>12000:continue
                        hints=self.search(goal,6,mode='type') if re.search(r'[^\W\d_]{2,}',goal) else []
                        via=[h['name'] for h in hints if h['kind'] in ('theorem','lemma')
                             and h['name'] not in names and h['name']!=target.removeprefix('@')
                             and re.fullmatch(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*",h['name'])][:2]
                        if rounds>1:
                            if '∧' in goal:via.insert(0,'And.intro')
                            if '∨' in goal:via[:0]=['Or.inl','Or.inr']
                            if '↔' in goal:via.insert(0,'Iff.intro')
                        selected_now[goal]=selected[goal]=via
                new=list(dict.fromkeys(request['suppliers']+[n for group in selected_now.values() for n in group]))[:100]
                if not any(r.get('obligations') for r in res['rows']):break
                if new==request['suppliers'] and not (decide and depth==1) and not any(
                        r.get('frontier') for r in res['rows']):break
                passes.append(dict(receipt=res.get('receipt'),suggestions=selected_now,
                                   cached=res['cached'],elapsed_s=res['elapsed_s']))
                request=dict(request,suppliers=new,decide=decide,rounds=depth)
                cfg=self._select_profile(cfg0,profile,base_names+new)
                res=run(cfg,request)
                if make_graph(target,res['rows'])['checked_applications']:break
            if passes:
                res.update(previous=first['rows'],first_receipt=first.get('receipt'),
                           suggested_suppliers=selected,passes=passes)
        if profile:res['profile']=profile
        if cfg.get('live_revision'):res['revision']=cfg['live_revision']
        res['graph']=make_graph(target,res['rows'])
        return res

    def gap(self,target,names=None,limit=6,check=False,suppliers=None,decide=False,expand=False,rounds=1,profile=None):
        if check:
            answer=self.resolve(target,names,limit,suppliers=suppliers,decide=decide,expand=expand,
                                rounds=rounds,profile=profile)
            for n in answer['graph']['nodes']:
                if n['kind']=='unresolved':
                    n['suggestions']=[r['id'] for r in self.search(n['text'],3,mode='type')]
            return answer
        if suppliers or decide or expand or rounds!=1 or profile:
            raise ValueError('Set check to use suppliers, decide or expansion')
        goal=target
        rows=[]
        if names:
            for name in names:
                matches=self.search(name,limit=1,exact=True)
                if matches:rows.extend(matches)
                else:rows.append(dict(id=None,name=name))
        else:
            if target.startswith('@'):
                hit=self.search(target[1:],limit=1,exact=True)
                if hit:goal=self.get(hit[0]['id'])['statement'] or target[1:]
            if len(goal)>12000:goal=goal[:5999]+' '+goal[-6000:]
            rows=self.search(goal,limit,mode='type')
        proposals=[]
        for r in rows:
            if not r['id']:
                proposals.append(dict(name=r['name'],status='not_retrieved'))
                continue
            full=self.get(r['id'])
            premises,conclusion,src=split_statement(full)
            proposals.append(dict(id=r['id'],name=r['name'],status='unverified_route',
                    evidence=full['status'],basis=src,obligations=premises,conclusion=conclusion,
                    warnings=warnings(full),patterns=full['extra'].get('patterns',[])[:3]))
        return dict(rows=proposals,graph=make_graph(target,proposals),
                    caveat='Syntactic inputs include data and instances. Use check to attempt actual unification.')

    def stats(self,guide=None):
        from .guide import HINT,request
        if guide is not None:
            return request(dict(guide=guide))
        snapshots=[dict(x) for x in self.db.execute("""SELECT s.label,s.origin,s.branch,
              s.rev,s.toolchain,strftime('%Y-%m-%dT%H:%M:%SZ',s.stamp,'unixepoch') AS indexed_utc,
              (SELECT count(*) FROM file f WHERE f.snap=s.id) AS paths,
              json_extract(s.meta,'$.declarations') AS published_declarations,
              json_extract(s.meta,'$.modules') AS modules
              FROM snapshot s WHERE s.origin!='project' ORDER BY s.id""")]
        for s in snapshots:
            s['declarations']=s['published_declarations']
            if s['declarations'] is None and s['origin'] in {'worktree','environment'}:
                s['declarations']=self.db.execute("""SELECT count(*) FROM
                  (SELECT DISTINCT f.body FROM file f JOIN snapshot s ON f.snap=s.id WHERE s.label=?) b
                  CROSS JOIN decl d INDEXED BY bybody WHERE d.body=b.body""",(s['label'],)).fetchone()[0]
            if s['origin']=='environment':
                from .link_index import status as search_index
                s['modules']=s['modules'] or s['paths']
                sid=self.db.execute('SELECT id FROM snapshot WHERE label=?',(s['label'],)).fetchone()[0]
                index=search_index(self.db,sid,s['rev'])
                s['proof_links']={k:index[k] for k in ('nodes','edges','scopes')} if index else None
            s['status']={'environment':'loaded','receipt':'receipt','night':'preview',
                         'tsv':'preview'}.get(s['origin'],'source')
        from .inventory import counts
        n,g=counts(self.db)
        return dict(guide=HINT,proof_profiles=sorted(self.config.get('profiles',{})),
                    snapshots=snapshots,stored_rows=n,graph_nodes=g)
