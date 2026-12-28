"""Term generation and ranking for the inexpensive retrieval stage."""
import math
import re
from .text import words
from . import prose
STOP=set("a an by of and the for is in on to all this those which with between from that if when under as has can be find show prove theorem lemma result about statement given holds where such then at over into its are every there some using or my our".split())
SYN=[('positive','pos','positivity'),('negative','neg'),('nonnegative','nonneg'),('equals','equal','equality','eq'),
     ('inequality','bound','le','estimate'),('equivalent','iff','equivalence'),('continuous','continuity'),
     ('finite','fintype','finset'),('integral','integrate'),('sum','summation','tsum'),
     ('monotonic','monotone','increasing'),('converges','tendsto','convergence'),
     ('unique','uniqueness'),('square','sq'),('real','ℝ'),('complex','ℂ'),('natural','nat','ℕ'),
     ('integer','int','ℤ'),('multiplication','mul','product'),('addition','add'),('subtraction','sub')]
SYNONYMS={w:set(g)-{w} for g in SYN for w in g}
WEIGHT={'preview':0,'source':1,'receipt':3,'loaded':4}
def tokens(s):
    raw=words(s).split()
    return [w for w in raw if w not in STOP and (len(w)>1 or w.isdigit())][:32] or raw[:8]

def retrieve_v1(db,q,maximum,restrict,bounds=None):
    toks=tokens(q)
    syn=set().union(*(SYNONYMS.get(w,set()) for w in toks))
    for w in toks:
        if w.endswith('s') and len(w)>4:syn.add(w[:-1])
    vs=sorted(set(toks)|syn)
    if not vs:return [],{}
    counts=dict(db.execute('SELECT term,doc FROM vocab WHERE term IN ('+','.join('?'*len(vs))+')',vs))
    if not counts:return [],{}
    order=sorted(counts,key=lambda w:(w not in toks,counts[w],w))
    exact=[w for w in order if w in toks]
    quote=lambda w:'"'+w+'"'
    searches=[]
    if exact:
        if re.search('[=≠<>↔→∧∃≥≤]',q):
            math_tokens=[w for w in words(q).split() if w in counts or len(w)==1][:14]
            if math_tokens:searches.append('signature : ('+' AND '.join(map(quote,math_tokens))+')')
        literals=[w.casefold() for w in re.findall(r'[^\W_]+',q) if w.casefold() in counts]
        if len(literals)>=2:
            searches.append(' AND '.join(map(quote,literals[:10])))
            important=sorted(set(literals),key=lambda x:(counts[x],x))
            searches.append(' AND '.join(map(quote,important[:2])))
        searches.append(' AND '.join(map(quote,exact[:8])))
        if len(exact)>2:searches.append(' AND '.join(map(quote,exact[:2])))
        if len(exact)>2:
            trio=list(map(quote,exact[:3]))
            searches.append(' OR '.join(f'({a} AND {b})' for a,b in
                                        [(trio[0],trio[2]),(trio[1],trio[2])]))
        if len(exact)>1:searches.append(quote(exact[0]))
    if len(order)>1 or not exact:
        searches.append('label : ('+' OR '.join(map(quote,order[:12]))+')')
        searches.append(' OR '.join(map(quote,order[:10])))
    hits={}
    for match in dict.fromkeys(searches):
        args=[match]
        clause=''
        if bounds:
            clause=' AND rowid BETWEEN ? AND ?'
            args.extend(bounds)
        if restrict:
            clause+=""" AND EXISTS (SELECT 1 FROM decl d CROSS JOIN file f CROSS JOIN snapshot s
                       WHERE d.id=terms.rowid AND f.body=d.body AND s.id=f.snap AND """+ ' AND '.join(k for k,v in restrict)+')'
            args.extend(v for k,v in restrict)
        sql="""SELECT rowid,bm25(terms,9,2,3) FROM terms WHERE terms MATCH ?"""+clause+" ORDER BY 2 LIMIT ?"
        size=max(maximum,500) if match.startswith('signature :') else maximum
        for ident,score in db.execute(sql,(*args,size)):
            hits[ident]=max(hits.get(ident,0),-score)
        if len(hits)>=min(24,maximum) or (hits and len(exact)==1):break
    return list(hits),hits

def ranker_v1(q,fp,scores):
    terms=set(tokens(q))
    related=set().union(*(SYNONYMS.get(w,set()) for w in terms))
    norm=lambda s:re.sub(r'\s+','',s.replace('->','→').replace('!=','≠'))
    fragments=[norm(x) for x in re.split(r'→|->',q) if len(norm(x))>=4]
    formula=bool(re.search('[=≠<>↔→∧∃≥≤]',q))
    literals={w.casefold() for w in re.findall(r'[^\W_]+',q) if len(w)>1 and w.casefold() not in STOP}
    proper=set(re.findall(r'\b\w*[A-Z]\w*\b',q)) if not formula else set()
    symbols=[re.compile(r'(?<!\w)'+re.escape(w)+r'(?!\w)') for w in proper]
    concepts=[prose.variants(w,SYNONYMS) for w in literals]
    def rank(r):
        nm=r['name']
        labels=set(words(nm).split())
        body=set(words(r['statement']+' '+(r['doc'] or '')).split())
        score=100 if nm==q or nm.endswith('.'+q) else 48 if nm.casefold()==q.casefold() else 0
        if r['status']=='preview':score-=8
        if r['kind'] in ('theorem','lemma'):score+=1
        sig=norm(r['statement'])
        if formula and fragments:
            score+=75*sum(f in sig for f in fragments)/len(fragments)
            if sig.endswith(fragments[-1]):score+=14
        elif len(q)>4 and norm(q) in sig:score+=20
        covered=terms&(labels|body)
        score+=20*len(covered)/max(1,len(terms))
        if len(terms)>1 and covered==terms:score+=10
        if literals and literals<=body:score+=32
        # Mixed mathematical prose often contains a case-sensitive Lean
        # symbol. Reward the symbol in the type before looser name matches.
        if symbols:
            aligned=sum(bool(sym.search(r['statement'])) for sym in symbols)
            score+=32*aligned/len(symbols)
            if aligned==len(symbols):
                score+=32+8*len(literals&body)+10*sum(not group.isdisjoint(labels|body) for group in concepts)
        if fp and r['shape']==fp:score+=70
        score+=12*len(terms&labels)+4*len(terms&body)+2*len(related&labels)+len(related&body)
        score+=2*math.log1p(scores.get(r['id'],0))+WEIGHT.get(r['status'],0)
        return -score,len(nm),nm
    return rank

def recent_ids(db,q,maximum):
    """Reserve room for separate project snapshots on a dense catalog.

    Branch and local projects can share a body. Treat their id bounds as
    candidate hints only. Search checks live manifests before returning a hit.
    """
    if not db.execute("SELECT 1 FROM snapshot WHERE origin IN ('tsv','night') LIMIT 1").fetchone():
        return []
    terms=set(tokens(q))
    if not terms:return []
    counts=dict(db.execute('SELECT term,doc FROM vocab WHERE term IN ('+','.join('?'*len(terms))+')',list(terms)))
    anchors=sorted(counts,key=lambda w:(counts[w],w))[:3]
    if not anchors:return []
    quote=lambda w:'"'+w+'"'
    phrase=' AND '.join(map(quote,anchors[:2]))
    tests=[' AND '.join(map(quote,anchors)),phrase]
    if re.search('[=≠<>↔→∧∃≥≤]',q):
        tests.insert(0,'signature : ('+' AND '.join(map(quote,[w for w in words(q).split() if w in counts or len(w)==1][:12]))+')')
    elif len(anchors)>=2:
        tests.append(' OR '.join(map(quote,anchors[:2])))
    chunks=[]
    for sid,group in db.execute("""SELECT id,origin FROM snapshot WHERE origin IN
                           ('receipt','worktree','git') ORDER BY stamp DESC LIMIT 12"""):
        if group=='git' and any(tag==group for tag,_,_ in chunks):continue
        lo,hi=db.execute("SELECT min(body),max(body) FROM file WHERE snap=?",(sid,)).fetchone()
        if lo is not None:chunks.append((group,lo,hi))
    chosen={}
    for tag,lo,hi in chunks:
        bounds=[db.execute(f"SELECT id FROM decl INDEXED BY bybody WHERE body BETWEEN ? AND ? ORDER BY body {order},id {order} LIMIT 1",(lo,hi)).fetchone() for order in ('ASC','DESC')]
        if not all(bounds):continue
        size=64 if tag=='git' else 96
        n=0
        for test in dict.fromkeys(tests):
            for i, in db.execute("SELECT rowid FROM terms WHERE terms MATCH ? AND rowid BETWEEN ? AND ? LIMIT ?",
                                 (test,bounds[0][0],bounds[1][0],size)):
                chosen[i]=None
                n+=1
            if n>=15:break
        # Include uncommon symbol spellings even when the two rarest terms
        # never occur together in the short statement.
        for literal in sorted(set(re.findall(r'\b\w*[A-Z]\w*\b',q)))[:3]:
            for i, in db.execute("SELECT rowid FROM terms WHERE terms MATCH ? AND rowid BETWEEN ? AND ? LIMIT 48",
                                 (quote(literal),bounds[0][0],bounds[1][0])):
                chosen[i]=None
    return list(chosen)[:max(400,maximum)]

def retrieve(db,q,maximum,restrict,bounds=None):
    groups = prose.plan(q,tokens(q),SYNONYMS)
    if restrict:return retrieve_v1(db,q,maximum,restrict,bounds)
    ids,scores=prose.candidates(db,groups,maximum) if groups else ([],{})
    if not ids:ids,scores=retrieve_v1(db,q,maximum,restrict)
    return list(dict.fromkeys(recent_ids(db,q,maximum)+ids)),scores


def ranker(q,fp,scores):
    groups=prose.plan(q,tokens(q),SYNONYMS) if not fp else None
    if not groups:
        return ranker_v1(q,fp,scores)
    def rank(r):
        name=r['name']
        labels=set(words(name).split())
        short=set(words(name.rsplit('.',1)[-1]).split())
        body=set(words(r['statement']+' '+(r['doc'] or '')).split())
        score=WEIGHT.get(r['status'],0) + (r['kind'] in ('theorem','lemma'))
        if r['status']=='preview':
            score-=8
        for w,group in groups.items():
            if not group.isdisjoint(short):
                score+=10 if w in short else 7
            elif not group.isdisjoint(labels):
                score+=5 if w in labels else 3
            if not group.isdisjoint(body):
                score+=6 if w in body else 4
        score+=4*math.log1p(scores.get(r['id'],0))
        return -score,len(name),name
    return rank
