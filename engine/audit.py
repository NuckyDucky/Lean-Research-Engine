"""Bounded dependency traversal. Keep independent environments separate."""
import json
import re
from collections import deque
from .search import JOIN,PROJECTION,summary

DEFAULT=('propext','Classical.choice','Quot.sound')

def warnings(r):
    x=r['extra']
    msg=[]
    if r['status'] in ('preview','source'):msg.append('unverified source')
    if x.get('holes') or re.search(r'\b(?:sorry|admit)\b',r['statement']):msg.append('possible proof hole')
    if r['kind']=='axiom':msg.append('declared axiom')
    if x.get('preview_cut'):msg.append('truncated source')
    if x.get('tree_omitted'):msg.append('expanded expression unavailable: '+str(x['tree_omitted']))
    props=[b['type'] for b in x.get('binders',[]) if b.get('prop')]
    if props:msg.append('propositional premises present')
    if 'False' in props or re.search(r':\s*False\s*[)}]|False\s*→',r['statement']):
        msg.append('possible vacuity: False premise')
    if x.get('conclusion') in props:msg.append('conclusion appears as a premise')
    if re.search(r'\([^():]+:\s*(.+?)\)\s*:\s*\1\s*$',r['statement']):
        msg.append('possible repeated premise in source')
    return msg

class Audit:
    def audit(self,ident,allow=None,forbid=None,max_nodes=None,depth=None,limit=30,details=False,
              scope=None,require=None,module_prefix=None,suppliers=None,consumer=False):
        if suppliers is not None:
            if any(x is not None for x in (require,allow,forbid,max_nodes,depth)) or details:
                raise ValueError('Use a separate audit for requirements, policies or traversal options')
            from .what_if import evaluate
            result=evaluate(self.db,self.get(ident),scope,suppliers,module_prefix,limit)
            if consumer:
                from .consumer import skeleton
                result['consumer']=skeleton(self.db,result)
            return result
        if consumer:
            raise ValueError('Use consumer with a supplier impact query')
        if scope not in (None,'full') or (require and scope is None):
            raise ValueError('Use scope=full for required paths')
        if module_prefix is not None and (scope!='full' or not module_prefix.strip() or len(module_prefix)>250):
            raise ValueError('Use a nonempty module_prefix with scope=full')
        if max_nodes is None:max_nodes=5000
        if depth is None:depth=64
        if min(max_nodes,depth,limit)<1:raise ValueError('Walk bounds must be positive')
        r=self.get(ident)
        extra=r['extra']
        from .what_if import Loaded
        graph=Loaded(self.db,r)
        edge_scope=extra.get('graph')

        def resolve(name):
            if edge_scope:
                item=self.db.execute("SELECT kind,deps FROM edges WHERE scope=? AND name=?",
                                     (edge_scope,name)).fetchone()
                if item and item[0]!='ambiguous':
                    return item[0],json.loads(item[1])
                return None
            return graph.lookup(name)
        allow=set(DEFAULT if allow is None else allow)
        forbidden=set(forbid or [])
        flags=warnings(r)
        deps=extra.get('dependencies')
        reported=extra.get('axioms')
        if 'sorryAx' in (reported or []):flags.append('sorryAx in closure')
        if reported is None:flags.append('no axiom closure on record')
        if deps is None:flags.append('no direct dependency record')
        parents={r['name']:None}
        queue=deque([(r['name'],0)])
        missing=[r['name']] if deps is None else []
        truncated=False
        adjacency={}
        axioms=set()
        while queue and deps is not None:
            n,k=queue.popleft()
            item=(r['kind'],deps) if not k else resolve(n)
            if item is None:
                missing.append(n)
                continue
            kind,ds=item
            if kind=='axiom':axioms.add(n)
            adjacency[n]=ds
            for child in ds:
                if child in parents:continue
                if len(parents)>=max_nodes or k>=depth:
                    truncated=True
                    continue
                parents[child]=n
                queue.append((child,k+1))
        # Iterative DFS records back edges, including legitimate recursion in definitions.
        active=set()
        done=set()
        cycles=[]
        todo=[(r['name'],False)]
        while todo:
            n,leave=todo.pop()
            if leave:
                active.remove(n)
                done.add(n)
            elif n not in done and n in adjacency:
                active.add(n)
                todo.append((n,True))
                for child in adjacency[n]:
                    if child in active:
                        if len(cycles)<limit:cycles.append([n,child])
                    elif child not in done:todo.append((child,False))
        def paths(names):
            hits={}
            for target in sorted(names&parents.keys()):
                path=[]
                n=target
                while n is not None:
                    path.append(n)
                    n=parents[n]
                hits[target]=path[::-1]
            return hits
        evidence=paths(forbidden)
        unknown=bool(missing or truncated or deps is None)
        if cycles:flags.append('graph back edges require interpretation')
        if evidence:flags.append('forbidden dependency reached')
        if 'sorryAx' in axioms:flags.append('proof hole reached in graph')
        if reported is not None and not unknown and axioms!=set(reported):
            flags.append('graph and reported axioms differ')
        out=dict(id=ident,name=r['name'],status=r['status'],label=r['label'],axioms=reported,
                 axiom_policy='unknown' if reported is None else
                    ('pass' if set(reported)<=allow and 'sorryAx' not in reported else 'fail'),
                 disallowed=sorted(set(reported or [])-allow),direct=(deps or [])[:limit],
                 direct_count=None if deps is None else len(deps),reached=len(parents)-1,
                 graph_complete=not unknown,missing=missing[:limit],missing_count=len(missing),
                 truncated=truncated,graph_axioms=sorted(axioms),back_edges=cycles,
                 forbidden_paths=evidence,flags=flags,
                 forbidden_status=('found' if evidence else 'unknown' if unknown else 'absent_in_graph')
                                   if forbidden else 'not_requested',
                 graph_axiom_policy=('fail' if axioms-allow or 'sorryAx' in axioms else
                                     'unknown' if unknown else 'pass'),
                 premises=[x for x in extra.get('binders',[]) if x.get('prop')])
        out.update(graph_source='indexed',revision=r['rev'])
        if not unknown and not edge_scope and r['status']=='loaded' and graph.lookup(r['name']):
            from .consumer_paths import consumer_paths
            out['consumer_paths']=consumer_paths(r,graph,set(require or []),forbidden,
                                                 max_nodes,depth,limit,adjacency=adjacency)
        if module_prefix is not None:
            owners={}
            unowned=0
            for name in parents:
                mod=graph.owner(name) if not edge_scope else None
                if not mod:unowned+=1
                elif mod.startswith(module_prefix):owners.setdefault(mod,name)
            first=next(iter(owners),None)
            out['module_trace']=dict(prefix=module_prefix,count=len(owners),sample=sorted(owners)[:limit],
                first=first,example=paths({owners[first]}) if first else {},unowned=unowned,
                complete=not unknown and not unowned,
                note='Distinct module names attributed by this Lean import. Repeated names may have other owners in other builds.')
        if require:
            required=set(require)
            hits=paths(required)
            out.update(scope='full',required_paths=hits,
                       required_status='found' if required==hits.keys() else 'unknown' if unknown else 'absent_in_graph')
        if details:out.update(reachable=sorted(set(parents)-{r['name']}),edges=adjacency)
        return out

    def compare(self,left,right,limit=12,max_nodes=None,depth=None):
        x,y=self.get(left),self.get(right)
        a,b=(self.audit(i,details=True,max_nodes=max_nodes,depth=depth) for i in [left,right])
        sx,sy=set(a['reachable']),set(b['reachable'])
        px,py=({z['type'] for z in t['premises']} for t in (a,b))
        def diff(u,v):return dict(count=len(u-v),sample=sorted(u-v)[:limit])
        return dict(left=summary(x),right=summary(y),same_toolchain_pin=bool(x['toolchain']) and x['toolchain']==y['toolchain'],
                    same_printed_statement=bool(x['statement']) and x['statement']==y['statement'],
                    same_normalized_tree=bool(x['extra'].get('tree')) and x['extra']['tree']==y['extra'].get('tree'),
                    same_fingerprint=bool(x['shape']) and x['shape']==y['shape'],
                    left_axioms=a['axioms'],right_axioms=b['axioms'],only_left_dependencies=diff(sx,sy),
                    only_right_dependencies=diff(sy,sx),only_left_premises=diff(px,py),only_right_premises=diff(py,px),
                    both_graphs_complete=a['graph_complete'] and b['graph_complete'],
                    note='Structural comparison only. Check each direction with Lean in one compatible environment.')

    def history(self,ident,against=None,limit=20):
        x=self.get(ident)
        condition='d.name=?'
        params=[x['name']]
        if x['shape']:
            condition+=' OR d.shape=?'
            params.append(x['shape'])
        rows=self.db.execute('SELECT '+PROJECTION+',d.shape,b.digest'+JOIN+' JOIN body b ON b.id=d.body WHERE ('+
            condition+') ORDER BY s.stamp DESC LIMIT 1000',params)
        hits=[]
        for r in rows:
            if against and r['label']!=against:continue
            if r['id']==ident and r['label']==x['label'] and r['path']==x['path']:continue
            match='same_content' if x['digest']==r['digest'] and x['line']==r['line'] else (
                'same_name' if x['name']==r['name'] else 'possible_rename')
            hits.append(dict(summary(r),match=match,same_shape=bool(x['shape']) and x['shape']==r['shape']))
            if len(hits)>=limit:break
        return dict(base=summary(x),other_occurrences=hits,against=against,
                    note='Absence in an indexed snapshot is not a proof of deletion or mathematical novelty.')
