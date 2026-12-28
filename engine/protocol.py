"""Small stdio MCP server. No ingestion endpoints or user-supplied imports."""
import json
import sys
from .store import encode
from .convenience import bind_refs, tree_pattern
from . import guide

FILTERS=dict(label='string',branch='string',toolchain='string',kind='string',status='string',imports='string',
             axioms='strings',depends='string',hypothesis='string',conclusion='string',exact='boolean',
             symbol='string',path='string',mode='string',rank='string',related_to='string')
TOOLS={
    'stats':('For shared work use share=find|show|thread|inbox|audit and query. List indexed snapshots and configured proof profiles. Pass guide="start" alone for workflows or guide="tools" for the API.',dict(guide='string',share='string',query='string',project='string',limit='integer',offset='integer',include_code='boolean',code_offset='integer',require='strings',forbid='strings'),[]),
    'search':('Rank names, symbols, prose or statements with dependency links. Use mode=type for formulas. Give label and related_to to focus results, or mode=related with a qualified name and label to explore its proof links.',
              dict(query='string',limit='integer',**FILTERS),['query']),
    'context':('Bound compact JSON by budget bytes or tokens (o200k_base). Both bounds apply if given.',
               dict(query='string',budget='integer',tokens='integer',limit='integer',**FILTERS),['query']),
    'get':('Inspect by ID or name. For a qualified name use module or caller (pinned reference) to select a loaded occurrence. compact includes a same-module dependency sample. pretty asks trusted Lean to render an expanded type. Choose at most one.',
           dict(ident='reference',label='string',pretty='boolean',compact='boolean',module='string',caller='reference'),['ident']),
    'equivalents':('Suggest normalized tree or syntactic fingerprint matches. No proof.',
                   dict(ident='reference',label='string',limit='integer'),['ident']),
    'tree':('Search Lean trees or subtrees. A bare name expands to ["const",name,"_"]. Alias c means const. _ matches anything, ?x is a shared variable.',
            dict(pattern='pattern',sub='boolean',limit='integer',label='string'),['pattern']),
    'compare':('Compare premises and dependencies. label selects the left and defaults a named right to the same snapshot. Set right_label for a different snapshot. Use module_prefix for owner changes and paths.',
               dict(left='reference',right='reference',label='string',right_label='string',module_prefix='string',limit='integer',max_nodes='integer',depth='integer'),['left','right']),
    'history':('Compare exact dependencies with matrix_only=true, ident, module, peers and focus. Set targets=true to suggest reviews. See guide targets. Find copies and possible renames. Set appendix=true with an exact name to compare dated entries and review decisions, * for collisions or ? for proposals. Add links=true to find direct users and alternate type matches across projects. Pass ident=leanref and joint=[other leanrefs] to check selected module collisions.',
               dict(ident='reference',label='string',against='string',limit='integer',offset='integer',appendix='boolean',links='boolean',joint='strings',targets='boolean',peers='strings',focus='strings',verify_focus='boolean',module='string',matrix_only='boolean',depth='integer',max_nodes='integer'),['ident']),
    'audit':('Use scope=full with require or forbid. Inspect target_paths, graph_complete and missing_count. module_prefix counts owner modules. With suppliers, simulate retaining theorem types on a complete extracted closure.',
             dict(ident='reference',label='string',scope='string',module_prefix='string',suppliers='strings',consumer='boolean',require='strings',allow='strings',forbid='strings',max_nodes='integer',depth='integer',
                  limit='integer',details='boolean'),['ident']),
    'gap':('Propose routes to target. Supply candidate names. Set check to run trusted Lean.',
           dict(target='string',names='strings',limit='integer',check='boolean',
                suppliers='strings',decide='boolean',expand='boolean',rounds='integer',profile='string'),['target']),
    'resolve':('Try candidates in configured Lean. Use @Full.Name as a target. Check status and policy.',
               dict(target='string',names='strings',limit='integer',
                    suppliers='strings',decide='boolean',expand='boolean',rounds='integer',profile='string'),['target'])
}
def schema(typ):
    if typ=='reference':
        return {'anyOf':[{'type':'integer','minimum':1},{'type':'string','minLength':1}],
                'description':'Positive declaration ID or unique name. Use a snapshot label to disambiguate.'}
    if typ=='pattern':
        return {'anyOf':[{'type':'array','minItems':1,'items':{}},{'type':'string','minLength':1}]}
    return {'type':'array','items':{'type':'string'}} if typ=='strings' else {'type':typ}

def catalog():
    tools=[{'name':k,'description':d,'inputSchema':{'type':'object',
            'properties':{name:schema(v) for name,v in params.items()},'required':required,
            'additionalProperties':False}} for k,(d,params,required) in TOOLS.items()]
    for tool in tools:
        if tool['name'] in ('search','context'):
            props=tool['inputSchema']['properties']
            props['rank'].update(enum=['linked','text'],default='linked',
                description='Use links in the selected import group when indexed. text uses the original ranking.')
            props['mode'].update(enum=['text','type','related'])
            props['related_to'].update(description='Qualified seed declaration. Requires an exact loaded label and linked ranking.')
        if tool['name']=='audit':
            props=tool['inputSchema']['properties']
            props['suppliers'].update(description='1–16 distinct theorem names. With up to 5, simulate every subset retaining each theorem type.')
            props['consumer'].update(description='Return an open Lean consumer and a pin manifest for a supported supplier cut. No files are written or checked.')
        if tool['name']=='stats':
            tool['inputSchema']['properties']['guide'].update(
                description=guide.HELP,enum=guide.topics(TOOLS))
    return tools

def dispatch(engine,name,params):
    # Discovery must never request a scan, wake a monitor or start a transaction.
    if name=='stats' and isinstance(params,dict) and 'guide' in params:
        return guide.request(params)
    if name=='history' and isinstance(params,dict) and ('targets' in params or 'matrix_only' in params):
        return _dispatch(engine,name,params)
    # Keep the binding, profile, graph and all lookups on the same snapshot.
    if getattr(engine,'readonly',False) and not engine.db.in_transaction:
        engine.db.execute('BEGIN')
        try:return _dispatch(engine,name,params)
        finally:engine.db.rollback()
    return _dispatch(engine,name,params)


def _dispatch(engine,name,params):
    if name not in TOOLS:raise ValueError('Unknown tool')
    _,paramspec,required=TOOLS[name]
    if not isinstance(params,dict) or set(params)-paramspec.keys() or set(required)-params.keys():
        raise ValueError('Invalid arguments for '+name)
    for key,v in params.items():
        t=paramspec[key]
        if t in ('reference','pattern'):
            if type(v) not in ((int,str) if t=='reference' else (list,str)):
                raise ValueError(f'Expected {t} for {key}')
            continue
        if type(v) is not dict(integer=int,strings=list,array=list,string=str,boolean=bool)[t]:
            raise ValueError(f'Expected {t} for {key}')
        if t=='strings' and (len(v)>100 or not all(isinstance(x,str) for x in v)):
            raise ValueError(f'Expected up to 100 strings for {key}')
        if t=='integer':
            low=0 if key in ('offset','code_offset') else 1
            high=dict(limit=100,max_nodes=400000,depth=1000,budget=100000).get(key,2**63-1)
            if not low<=v<=high:
                raise ValueError(f'Argument outside range: {key} must be {low}..{high}')
    if name=='stats':
        if 'share' in params:
            from .share_cli import mcp
            return mcp(engine,**params)
        if set(params).intersection(('query','include_code','code_offset','require','forbid')):
            raise ValueError('Use these flags with share. See guide share.')
    if name=='history':
        params = dict(params)
        if params.pop('targets',False) or params.get('matrix_only'):
            if params.keys()-{'ident','label','peers','focus','limit','depth','max_nodes','verify_focus','module','matrix_only'}:
                raise ValueError('Use targets separately from appendix and history options')
            from .targets import plan
            return plan(engine,**params)
        if params.keys() & {'peers','focus','depth','max_nodes','verify_focus','module','matrix_only'}:
            raise ValueError('Use dependency review options with targets=true')
        if params.pop('appendix', False):
            if 'label' in params or 'against' in params:
                raise ValueError('The appendix covers all publications. Omit label and against.')
            from .names import appendix
            return appendix(engine.db, **params)
        if 'joint' in params:
            raise ValueError('Use joint with appendix=true')
        if 'links' in params:
            raise ValueError('Use links with appendix=true')
        if 'offset' in params:
            raise ValueError('Use offset with appendix=true')
    if name=='get' and ('module' in params or 'caller' in params or params.get('compact')):
        from .targets import scoped_get, enrich_compact
        from .name_log import _transaction
        with _transaction(engine.db):
            if 'module' in params or 'caller' in params:
                ident=scoped_get(engine,params['ident'],params.get('label'),params.get('module'),params.get('caller'))
            else:
                ident=bind_refs(engine,name,params)['ident']
            result=engine.get(ident,pretty=params.get('pretty',False),compact=params.get('compact',False))
            return enrich_compact(engine.db,result) if params.get('compact') else result
    if name=='tree':
        params=dict(params,pattern=tree_pattern(params['pattern']))
    elif 'reference' in paramspec.values():
        params=bind_refs(engine,name,params)
    return getattr(engine,name)(**params)

VERSIONS=('2025-11-25','2025-06-18','2025-03-26','2024-11-05')
def serve(engine,trust_terms=False):
    engine.config=dict(engine.config,allow_terms=trust_terms) if engine.config else {}
    ready=False
    for line in sys.stdin.buffer:
        reqid=None
        try:
            req=json.loads(line)
            if not isinstance(req,dict) or req.get('jsonrpc')!='2.0' or not isinstance(req.get('method'),str):
                raise ValueError('Invalid request')
            method=req['method']
            if 'id' not in req:continue
            reqid=req['id']
            p=req.get('params',{})
            if not isinstance(p,dict):raise ValueError('Bad params')
            if method=='initialize':
                requested=p.get('protocolVersion')
                result={'protocolVersion':requested if requested in VERSIONS else VERSIONS[0],
                        'capabilities':{'tools':{'listChanged':False}},
                        'serverInfo':{'name':'lean-research','version':'0.7.1'}}
                ready=True
            elif method=='ping':result={}
            elif not ready:raise ValueError('Initialize first')
            elif method=='tools/list':result={'tools':catalog()}
            elif method=='tools/call':
                try:
                    data=dispatch(engine,p.get('name'),p.get('arguments',{}))
                    value=encode(data)
                    if len(value.encode())>2_000_000:raise ValueError('Narrow this request to under 2 MB')
                    result={'content':[{'type':'text','text':value}],'isError':False}
                except Exception as err:
                    result={'content':[{'type':'text','text':str(err)[:1600]}],'isError':True}
            else:raise LookupError('Unknown method')
            msg={'result':result}
        except Exception as err:
            code=-32700 if isinstance(err,(json.JSONDecodeError,UnicodeError)) else -32601 if isinstance(err,LookupError) else -32600
            msg={'error':{'code':code,'message':str(err)[:400]}}
        sys.stdout.buffer.write((encode(dict(jsonrpc='2.0',id=reqid,**msg))+'\n').encode())
        sys.stdout.buffer.flush()
