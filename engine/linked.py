"""Bounded sparse neighborhood queries on the committed search matrix."""
from collections import defaultdict
import math
import re
from .link_index import status,unpack


def metadata(db,label=None):
    selected={}
    for sid,name,rev in db.execute("SELECT id,label,rev FROM snapshot WHERE origin='environment'"+
                (" AND label=?" if label else ""), (label,) if label else ()):
        if status(db,sid,rev):selected[name,rev]=sid
    return selected


def search_bounds(db,label):
    # Range-skip inactive postings. The search still checks active file membership.
    for sid in metadata(db,label).values():
        bounds=[db.execute("SELECT decl FROM proof_links WHERE snap=? ORDER BY decl "+
                  direction+" LIMIT 1",(sid,)).fetchone() for direction in ('ASC','DESC')]
        if all(bounds):return bounds[0][0],bounds[1][0]
    return None


def blocks(db,sid,ids,full=False):
    ids=list(dict.fromkeys(ids))
    fields='decl,grp,authority,incoming,outgoing'
    if full:fields+=',suppliers,users'
    for start in range(0,len(ids),256):
        part=ids[start:start+256]
        yield from db.execute('SELECT '+fields+' FROM proof_links WHERE snap=? AND decl IN ('+
                              ','.join('?'*len(part))+')',(sid,*part))


class Neighborhood:
    """Direct citations, reverse citations and two-step walks with a shared supplier."""
    def __init__(self,db,label,seed):
        if not label or not seed or len(seed)>2048:
            raise ValueError('Specify a loaded snapshot label and one qualified seed name')
        self.name=seed
        matches=db.execute("""SELECT s.id,s.rev,d.id FROM decl d JOIN file f ON d.body=f.body
                JOIN snapshot s ON s.id=f.snap WHERE s.label=? AND d.name=? AND d.status='loaded' LIMIT 2""",
                (label,seed)).fetchall()
        if len(matches)!=1:raise ValueError('Seed must be a unique loaded name in the selected label')
        self.sid,self.rev,self.ident=matches[0]
        if not status(db,self.sid,self.rev):
            raise ValueError('No current proof search index for this label. Refresh the index or use rank=text without a seed.')
        row,=blocks(db,self.sid,[self.ident],True)
        self.group=row['grp']
        self.links={}
        self.via={}
        self.shared=defaultdict(float)
        suppliers=unpack(row['suppliers'])
        users=unpack(row['users'])
        self.degree=len(suppliers)+len(users)
        for i in users:self.links[i]='uses_seed'
        for i in suppliers:self.links[i]='supplies_seed'
        # Bound two-hop work. Prefer rare shared references over ubiquitous notation.
        candidates=sorted(blocks(db,self.sid,suppliers),key=lambda r:(r['incoming'],r['decl']))
        bridges=[r['decl'] for r in candidates if r['incoming']<=128][:32]
        clipped=len(bridges)<len(suppliers)
        for bridge in blocks(db,self.sid,bridges,True):
            if bridge['outgoing']>32:clipped=True
            hub=bridge['decl']
            for j in unpack(bridge['users']):
                if j==self.ident:continue
                self.shared[j]+=1/math.log2(2+bridge['incoming'])
                self.via.setdefault(j,hub)
            for j in unpack(bridge['suppliers'])[:32]:
                if j!=self.ident and j not in self.links:
                    self.links[j]='indirect_supplier'
                    self.via[j]=hub
        self.links.update({k:'shared_supplier' for k in self.shared if k not in self.links})
        # Bound candidate joins on very high-degree seeds. The stored graph is untruncated.
        self.candidates=list(dict.fromkeys([*suppliers[:512],*users[:512],
            *sorted(self.shared,key=lambda j:(-self.shared[j],j))[:320],
            *[j for j,relation in self.links.items() if relation=='indirect_supplier'][:128]]))
        self.bounded=clipped or self.degree>1024 or len(self.links)>len(self.candidates)
        self.bridge_names=dict(db.execute('SELECT id,name FROM decl WHERE id IN ('+
            ','.join('?'*len(bridges))+')',bridges)) if bridges else {}

    def describe(self,i):
        relation=self.links.get(i,'same_group')
        detail=dict(seed=self.name,relation=relation,bounded=self.bounded)
        if relation in ('shared_supplier','indirect_supplier'):
            detail['via']=self.bridge_names[self.via[i]]
        return detail


def rerank(db,rows,rank,label,seed,neighbors,query):
    """Give exact names priority. Graph scores are navigational hints only."""
    by_scope=metadata(db,label)
    wanted=defaultdict(set)
    for r in rows:
        sid=by_scope.get((r['label'],r['rev']))
        if sid and r['status']=='loaded':wanted[sid].add(r['id'])
    links={}
    for sid,ids in wanted.items():
        for edge in blocks(db,sid,ids):
            links[sid,edge['decl']]=edge
    details={}
    scored=[]
    # Match argument order in elaborated expressions even when infix notation
    # becomes Eq, Neg.neg etc. Do not award a match for a bare shared symbol.
    fragments=[]
    if not neighbors and re.search('[=≠<>↔→∧∃≥≤]',query):
        for fragment in re.findall(r"(?<!\w)[\w']{2,}(?:\s+[\w']+){1,5}",query)[:8]:
            fragments.append(re.compile(r"(?<!\w)"+r"\s+".join(map(re.escape,fragment.split()))+r"(?!\w)"))
    for pos,r in enumerate(rows):
        key=(r['label'],r['rev'],r['id'])
        sid=by_scope.get(key[:2])
        i=r['id']
        link=links.get((sid,i))
        if seed and (not link or link['grp']!=seed.group or sid!=seed.sid):continue
        base=rank(r) if not neighbors else (0,len(r['name']),r['name'])
        bonus=0.
        if link:
            authority=link['authority']
            detail=dict(scope='local',import_group=link['grp'] or None,
                        users=link['incoming'],suppliers=link['outgoing'],
                        pagerank=round(authority,5))
            bonus=min(4.,math.log1p(authority)*1.7)
            if not neighbors and r['kind'] in ('theorem','lemma'):bonus+=1.5
            if fragments:
                matched=sum(bool(f.search(r['statement'])) for f in fragments)
                if matched:
                    bonus+=24*matched/len(fragments)
                    detail['matched_applications']=matched
            if seed:
                reason=seed.describe(i)
                detail.update(reason)
                relation=reason['relation']
                bonus+={'supplies_seed':36,'uses_seed':30,'shared_supplier':9,
                        'indirect_supplier':12,'same_group':0}[relation]
                bonus+=min(6,seed.shared.get(i,0)*3)
                if neighbors:
                    if r['kind'] in ('theorem','lemma'):bonus+=7
                    if r['name'].startswith('_') or '._' in r['name']:bonus-=18
                    if r['name'].rpartition('.')[0]==seed.name.rpartition('.')[0]:bonus+=4
                    # Prefer references with focused reuse over generic hubs for discovery.
                    bonus-=min(6,math.log1p(link['incoming']))
            details[key]=detail
        # An exact short name supplied by the seed is more specific than
        # matching that same word repeatedly in an unrelated statement.
        priority=0 if r['name']==query else 3
        if seed and not neighbors and priority and r['name'].endswith('.'+query):
            priority={'supplies_seed':1,'uses_seed':2}.get(seed.links.get(i),3)
        scored.append(((priority,base[0]-bonus,*base[1:],pos),r))
    return [r for _,r in sorted(scored,key=lambda t:t[0])],details
