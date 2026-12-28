"""Offline English variants and bounded posting-list selection."""
import re

GROUPS = [
    "limit limits converges converge convergence tends tend tendsto",
    "zero zeros vanish vanishes vanishing 0",
    "one 1", "two 2", "three 3", "agree agrees same equal equality eq",
    "difference differences diff sub subtraction", "sequence sequences attop",
    "characterize characterizes characterizing iff equivalent equivalence",
    "frequently often infinitely", "divisible divides dvd divisibility",
    "powers power pow", "absolute abs", "bounded bound bounds estimate estimates le",
    "nonzero ne",
]
RELATED = {w: set(g.split()) for g in GROUPS for w in g.split()}
FILLER = set("any how what would could does do which who we via each also only both their implies forces".split())


def variants(term, synonyms):
    forms = {term}
    if term.isascii() and term.isalpha() and len(term)>3:
        if term.endswith("s") and not term.endswith("ss"):
            forms.add(term[:-1])
        if term.endswith("ies"):
            forms.add(term[:-3]+"y")
        for ending in ("ing", "ed", "es", "ity", "ation"):
            if term.endswith(ending) and len(term)>=len(ending)+3:
                root = term[:-len(ending)]
                forms.update((root,root+"e"))
                if root[-1]==root[-2]:
                    forms.add(root[:-1])
    return forms.union(*(RELATED.get(w,set()) | synonyms.get(w,set()) for w in forms))


def plan(q, terms, synonyms):
    if re.search(r"[a-z][A-Z]|\b[A-Z][a-z]?\b|\w\.\w",q) or len(terms)<3 or not re.fullmatch(r"[\w\s,.'?-]+",q) or "_" in q:
        return None
    return {w: variants(w,synonyms) for w in terms if w not in FILLER}


def candidates(db, groups, maximum):
    terms = sorted(set().union(*groups.values()))
    counts = dict(db.execute("SELECT term,doc FROM vocab WHERE term IN ("+
                             ",".join("?"*len(terms))+")", terms))
    # Prefer one rare anchor per concept. Limit posting volume on large archives.
    selected = []
    for term, group in groups.items():
        present = group & counts.keys()
        if present:
            best = min(present,key=lambda s:(s!=term,counts[s],s))
            selected.append((counts[best],best))
    ordered = sorted(set(selected)) + sorted((n,w) for w,n in counts.items())
    chosen = []
    budget = 3200
    for n,w in ordered:
        if w in chosen or n>budget:
            continue
        chosen.append(w)
        budget-=n
        if len(chosen)>=14:
            break
    # FTS5 contentless detail=column gives zero BM25 on this store.
    # Merge independent postings instead of taking the earliest row IDs.
    hits = {}
    for word in chosen:
        weight = (2 if word in groups else 1) * (1+50/(counts[word]+20))
        for ident, in db.execute("SELECT rowid FROM terms WHERE terms MATCH ?",('"'+word+'"',)):
            hits[ident]=hits.get(ident,0)+weight
        for ident, in db.execute("SELECT rowid FROM terms WHERE terms MATCH ?",('label : "'+word+'"',)):
            hits[ident]=hits.get(ident,0)+weight*0.85
    # Dense archives need co-occurrences, since even one frequent word
    # can exceed the entire independent posting budget.
    if sum(n for n,_ in selected)>5000:
        anchors=[]
        for term, group in groups.items():
            forms=[w for w in group if 15<=counts.get(w,0)<=18000]
            if forms:
                forms.sort(key=lambda w:(w!=term,abs(len(term)-len(w)),counts[w],w))
                anchors.append((counts[forms[0]],"("+" OR ".join('"'+w+'"' for w in forms[:3])+")"))
        anchors=sorted(anchors)[:6]
        for i,(_,word) in enumerate(anchors[:-1]):
            rest=" OR ".join(w for _,w in anchors[i+1:])
            query="label : ("+word+" AND ("+rest+"))"
            for ident, in db.execute("SELECT rowid FROM terms WHERE terms MATCH ? LIMIT 160",(query,)):
                hits[ident]=hits.get(ident,0)+12
    # Long histories repeat declarations across many branches. Reserve postings
    # from source and receipt ranges before unrelated previews exhaust the list.
    # Ranges are hints only. Final membership is checked against active manifests.
    dense=max(counts.values(),default=0)>5000
    if dense:
        for origins in (("git","worktree"),("receipt","source")):
            ends=db.execute("""SELECT min(body),max(body) FROM file WHERE snap IN
                (SELECT id FROM snapshot WHERE origin IN (?,?))""",origins).fetchone()
            if ends[0] is None:continue
            bounds=[db.execute(f"""SELECT id FROM decl INDEXED BY bybody WHERE body BETWEEN ? AND ?
                       ORDER BY body {order},id {order} LIMIT 1""",ends).fetchone()
                    for order in ("ASC","DESC")]
            if not all(bounds):continue
            lo,hi=bounds[0][0],bounds[1][0]
            for w,group in list(groups.items())[:10]:
                forms=sorted(group & counts.keys(),key=lambda k:(k!=w,counts[k],k))[:4]
                if not forms:continue
                query=" OR ".join('"'+s+'"' for s in forms)
                for col,n,value in (("label : (",100,1.3),("(",180,1.0)):
                    for i, in db.execute("""SELECT rowid FROM terms WHERE terms MATCH ?
                            AND rowid BETWEEN ? AND ? LIMIT ?""",(col+query+')',lo,hi,n)):
                        hits[i]=hits.get(i,0)+value
    size=max(160,maximum//4) if dense else max(48,maximum//4)
    return sorted(hits,key=hits.get,reverse=True)[:size],hits
