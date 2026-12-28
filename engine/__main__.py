"""Command-line interface. Output is UTF-8 JSON or newline-delimited MCP."""
import argparse
import json
from pathlib import Path
import sys
from . import Engine,guide
from .protocol import TOOLS,dispatch,serve
from .store import encode

def parser():
    p=argparse.ArgumentParser(prog='lean-research',
        description='Start with "guide" for example workflows or "guide tools" for the API.')
    p.add_argument('--db',type=Path,default=Path('.data/research.db'))
    p.add_argument('--config',type=Path,help='Trusted local Lean configuration JSON')
    commands=p.add_subparsers(dest='command',required=True)
    commands.add_parser('catalogue',help='Private backup, restore, verification and automation. See catalogue --help')
    from . import share_cli
    share_cli.parser(commands)
    from . import target_queue
    target_queue.parser(commands)
    names=commands.add_parser('names',help='Theorem appendix. Use a full name, a leanref, * for collisions or ? for reviews')
    names.add_argument('ident')
    names.add_argument('--links',action='store_true',help='Include direct users and matching type shapes across active profiles')
    names.add_argument('--joint',nargs='+',default=argparse.SUPPRESS,help='Check the selected leanref together with these additional leanrefs')
    names.add_argument('--limit',type=int,default=10)
    names.add_argument('--offset',type=int,default=0)
    log=commands.add_parser('name-record',help='Append a local nomination or owner decision. Never edits Lean files.')
    log.add_argument('name')
    log.add_argument('action',choices=('draft','propose','preferred','alias','retired','reopen'))
    log.add_argument('--ref',default='')
    for flag in ('actor','reason','expected'):
        log.add_argument('--'+flag,required=True)
    help_page=commands.add_parser('guide',help='Offline agent guide and tool schemas',description=guide.HELP)
    help_page.add_argument('guide',metavar='topic',nargs='?',default='start',
                           help=', '.join(guide.topics(TOOLS)))
    src=commands.add_parser('index',help='Index Lean source directory, file or ZIP')
    src.add_argument('path')
    src.add_argument('--label',default='local')
    src.add_argument('--jobs',type=int,default=2)
    src.add_argument('--toolchain',default='')
    git=commands.add_parser('git',help='Read a Git tree at a local ref or commit')
    git.add_argument('repo')
    git.add_argument('ref')
    git.add_argument('--label')
    git.add_argument('--toolchain',default='')
    lean=commands.add_parser('extract',help='Extract named declarations or all from configured modules')
    lean.add_argument('names',nargs='*')
    lean.add_argument('--label',default='lean')
    server=commands.add_parser('serve',help='Serve read-only index via MCP stdio')
    server.add_argument('--trust-terms',action='store_true')
    for cmd,(doc,spec,required) in TOOLS.items():
        sub=commands.add_parser(cmd,help=doc,description=doc)
        for key,t in spec.items():
            arg=key if key in required else '--'+key.replace('_','-')
            kwargs={'default':argparse.SUPPRESS}
            if t=='strings':kwargs['nargs']='*'
            elif t=='reference':
                kwargs.update(type=str,help='Positive ID or unique declaration name')
            elif t=='pattern':
                kwargs.update(type=str,help='Bare Lean name or tagged JSON expression array')
            elif key=='guide':kwargs['help']=guide.HELP
            elif key=='mode':kwargs['choices']=['text','type','related']
            elif key=='rank':kwargs.update(choices=['linked','text'],help='Prefer proof links (default) or use text ranking only')
            elif key=='related_to':kwargs['help']='Focus on neighbors of this qualified name in --label'
            elif key in ('label','right_label') and cmd=='compare':
                kwargs.update(type=str,help='Select left and default named right snapshot' if key=='label' else 'Override the right snapshot')
            elif t=='boolean':kwargs['action']='store_true'
            else:kwargs['type']=dict(integer=int,string=str,array=json.loads)[t]
            sub.add_argument(arg,**kwargs)
    return p

def main():
    if sys.argv[1:2] == ['catalogue']:
        from .catalogue import main as catalogue_main
        return catalogue_main(sys.argv[2:])
    args=vars(parser().parse_args())
    cmd=args.pop('command')
    db=args.pop('db')
    path=args.pop('config')
    try:
        if cmd=='guide' or (cmd=='stats' and 'guide' in args):
            sys.stdout.buffer.write((encode(guide.request(args))+'\n').encode())
            return
        if cmd in ('targets','target-note','target-log'):
            from .target_queue import run as run_target
            result=run_target(db,cmd,args)
            sys.stdout.buffer.write((encode(result)+'\n').encode())
            return
        if cmd=='share':
            from . import share_cli
            from contextlib import closing
            db=db.resolve(strict=True)
            with closing(Engine(db,readonly=args['operation'] in share_cli.READ_DB)) as cli:
                result=share_cli.run(cli,db.parent,**args)
            sys.stdout.buffer.write((encode(result)+'\n').encode())
            return
        if cmd=='name-record':
            import sqlite3
            from contextlib import closing
            from .names import decide
            with closing(sqlite3.connect(db.resolve(strict=True).as_uri()+'?mode=rw',uri=True,timeout=10)) as con:
                con.row_factory=sqlite3.Row
                if con.execute('PRAGMA user_version').fetchone()[0]!=1 or not con.execute(
                        "SELECT 1 FROM sqlite_schema WHERE name='snapshot'").fetchone():
                    raise ValueError('Expected an existing research catalogue')
                result=decide(con,**args)
            sys.stdout.buffer.write((encode(result)+'\n').encode())
            return
        if cmd=='names':
            cmd='history'
            args['appendix']=True
        cfg=json.loads(path.read_text('utf-8-sig')) if path else {}
        e=Engine(db,readonly=cmd not in ('index','git','extract'),config=cfg,agent=True)
        try:
            if cmd=='index':result=e.index(args.pop('path'),**args)
            elif cmd=='git':result=e.index_git(**args)
            elif cmd=='serve':return serve(e,args['trust_terms'])
            elif cmd=='extract':
                from .lean import run
                if not cfg:raise ValueError('Specify --config with trusted local Lean imports')
                data=run(cfg,dict(action='extract',names=args['names']))
                result=e.environment(data,args['label'],cfg.get('sources'))
                result.update(cached=data['cached'],receipt=data['receipt'],elapsed_s=data['elapsed_s'])
            else:result=dispatch(e,cmd,args)
            sys.stdout.buffer.write((encode(result)+'\n').encode())
        finally:e.close()
    except Exception as err:
        sys.stderr.buffer.write((encode({'error':str(err)})+'\n').encode())
        return 1

if __name__=='__main__':
    raise SystemExit(main())
