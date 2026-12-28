"""Approximate source adapter, extending prior_index.py and Proofs/lean_index.py.
No Lean evaluation. Regexes only ever produce discovery evidence.
"""
import re
from .store import digest

CAMEL=re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])|(?<=[a-zA-Z])(?=\d)")
WORDS=re.compile(r"[^\W_]+",re.UNICODE)
BIND=re.compile(r'([({\[⦃])\s*([\wσπτραβγ₁₂₃₄₅\' ]+?)\s*:(?!=)')
TOKEN=re.compile(r'«[^»\n]+»|[\w\'.]+|:=|=>|->|<->|<=|>=|!=|\S')
OPS={'->':'→','<->':'↔','<=':'≤','>=':'≥','!=':'≠','Nat':'ℕ','Int':'ℤ','Real':'ℝ','Rat':'ℚ','Complex':'ℂ','forall':'∀','fun':'λ'}
MASK=re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
BLOCK=re.compile(r'/-|-/')
HEAD=re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|public|local|unsafe|partial|nonrec|meta|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|axiom|opaque|inductive|instance|namespace|section|end|variable|include|open|import|example|#\w+)\b"
    r"(?:[ \t]+((?:«[^»\n]+»|[^\s:({}\[\]⦃⦄])+))?")
def words(s):
    return ' '.join(dict.fromkeys(w.casefold() for x in WORDS.findall(s)
                                    for w in (x,*CAMEL.split(x)) if w))
def shape(s):
    """Cheap binder-renaming fingerprint. Nested scopes require Lean for certainty."""
    ids={}
    for m in BIND.finditer(s):
        for x in m[2].split():
            ids.setdefault(x,'$'+str(len(ids)))
    tokens=TOKEN.findall(s.lstrip(' :'))
    return digest(' '.join(ids.get(x,OPS.get(x,x)) for x in tokens).encode())

def mask(t):
    pieces=[]
    pos=0
    docs=[]
    while (m:=MASK.search(t,pos)):
        pieces.append(t[pos:m.start()])
        pos=m.end()
        if m[0]=='/-':
            depth=1
            while depth and (b:=BLOCK.search(t,pos)):
                pos=b.end()
                depth+=1 if b[0]=='/-' else -1
            if depth:pos=len(t)
            if t.startswith('/--',m.start()):
                docs.append((pos,t[m.start()+3:pos-2].strip()[:3000]))
        pieces.append(re.sub(r'[^\n]',' ',t[m.start():pos]))
    return ''.join(pieces)+t[pos:],docs

def parse(data,*,fingerprint=True):
    """Recheck file-local evidence even when the caller caches lexical work."""
    text=data.decode('utf-8-sig')
    s,docs=mask(text)
    heads=list(HEAD.finditer(s))
    imports=re.findall(r'(?m)^\s*(?:public\s+|meta\s+|private\s+)*import\s+([\w.]+)',s)
    scope=[]
    records=[]
    last=di=0
    line=1
    for i,m in enumerate(heads):
        line+=s.count('\n',last,m.start())
        last=m.start()
        kind,n=m.groups()
        doc=''
        while di<len(docs) and docs[di][0]<=last:
            if not s[docs[di][0]:last].strip():doc=docs[di][1]
            di+=1
        if kind in ('namespace','section'):
            scope.append(n if n and kind=='namespace' else '')
            continue
        if kind=='end':
            if scope:scope.pop()
            continue
        if not n or n=='_' or kind in ('open','import','variable','include','example') or kind.startswith('#'):
            continue
        if n.startswith('_root_.'):name=n[7:]
        else:name='.'.join(x for x in scope+[n] if x)
        end=heads[i+1].start() if i+1<len(heads) else len(s)
        rest=s[m.end():end]
        # Preserve strings in the displayed signature. Use masked text only for boundaries.
        length=len(rest)
        lets=0
        for boundary in re.finditer(r'\blet\b|:=|\bwhere\b|(?m:^[ \t]*\|[ \t])',rest):
            if boundary[0]=='let':
                lets+=1
            elif boundary[0]==':=' and lets:
                lets-=1
            else:
                length=boundary.start()
                break
        sig=' '.join(text[m.end():m.end()+min(length,12000)].split())
        proof=rest[length:]
        extra={'holes':sorted(set(re.findall(r'\b(?:sorry|admit)\b',rest))),
               'patterns':re.findall(r'\b(?:exact|refine|apply|rw|simp|simpa|have|obtain|convert|calc|linarith|ring)\b[^\n]{0,96}',proof)[:6],
               'preview_cut':length>12000}
        records.append((line,kind,name,sig,doc,shape(sig) if fingerprint and sig else None,'source',extra))
    return imports,records
