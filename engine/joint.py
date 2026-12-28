"""Read-only joint-import preflight over active catalogue occurrences.

A module can introduce an output conflict even when the selected declaration
names differ. Operator-supplied object pins are evidence of intended inputs only.
"""
from collections import defaultdict
import json
import ntpath
import re

from . import name_index

_HASH = re.compile('[0-9a-f]{64}')
_PREVIEWS = """SELECT s.label,f.path,f.body
    FROM snapshot s CROSS JOIN file f
    WHERE s.origin!='environment' AND f.snap=s.id
    ORDER BY s.id,f.path"""


def _output(module):
    # Lean's dotted module path, also accepting slash-style exported markers.
    return re.sub(r'[.\\/]', '/', module)+'.olean'


def _modules(db, refs):
    unique = {}
    for ref in dict.fromkeys(refs):
        pin = name_index.resolve(db,ref)
        if not pin['active']:
            raise ValueError('Joint preflight requires active leanrefs')
        identity = tuple(pin[k] for k in ('label','revision','group','module'))
        if identity not in unique:
            row = {k:pin[k] for k in ('label','revision','group','module','path','toolchain')}
            sha, = db.execute("SELECT json_extract(extra,'$.source_sha256') FROM decl WHERE id=?",
                              (pin['id'],)).fetchone()
            unique[identity] = dict(row,output=_output(pin['module']),refs=[],
                                    source_sha256=sha,object_sha256=None)
        unique[identity]['refs'].append(ref)
    return list(unique.values())


def _libraries(db, modules):
    """Compare only metadata stored at publication. Never open arbitrary catalogue paths."""
    from .ingest import _bound_version
    sets = defaultdict(list)
    for i, row in enumerate(modules):
        sets[(row['label'],row['revision'],row['group'])].append(i)
    libraries = []
    files = defaultdict(list)
    covered = 0
    for (label, revision, group), owners in sets.items():
        index = len(libraries)
        view = dict(label=label,revision=revision,group=group,owners=owners,state='unavailable')
        libraries.append(view)
        raw, = db.execute('SELECT meta FROM snapshot WHERE label=? AND rev=?',(label,revision)).fetchone()
        meta = json.loads(raw or '{}')
        bindings = meta.get('source_bindings', {})
        if not bindings or revision != _bound_version(meta.get('worker_fingerprint'),bindings):
            view['reason'] = 'No operator-pinned object map for this publication'
            continue
        objects = {_output(m):pair['object_sha256'] for m,pair in bindings.items()}
        for path,h in objects.items():
            files[path.casefold()].append((index,path,h))
        matched = 0
        for i in owners:
            row = modules[i]
            pair = bindings.get(row['module'])
            if pair and pair['path'] == row['path']:
                row.update(source_sha256=pair['source_sha256'],object_sha256=pair['object_sha256'])
                matched += 1
        covered += matched
        view.update(state='covered' if matched == len(owners) else 'partial' if matched else 'unavailable',
                    objects=len(objects), basis='operator_pinned_pair')
    state = 'complete' if covered == len(modules) else 'partial' if covered else 'unavailable'
    return dict(state=state,selected_modules=len(modules),covered_modules=covered,
                libraries=libraries),files


def _collisions(modules,files):
    outputs = defaultdict(list)
    for i,row in enumerate(modules):
        outputs[row['output'].casefold()].append(i)
    for owners in outputs.values():
        if len(owners)>1:
            paths = [modules[i]['output'] for i in owners]
            yield dict(kind='module_path',path=paths[0],owners=owners,
                       match='exact' if len(set(paths))==1 else 'windows_casefold')
    for entries in files.values():
        if len(entries)>1 and len({h for _,_,h in entries})>1:
            yield dict(kind='library_object',path=entries[0][1],
                       match='exact' if len({p for _,p,_ in entries})==1 else 'windows_casefold',
                       objects=[dict(library=i,path=p,sha256=h) for i,p,h in entries])


def _warnings(db,modules):
    # Compare preview metadata in one pass. No tree scans or source reads.
    wanted = defaultdict(list)
    for i,row in enumerate(modules):
        stem = ntpath.basename(row['output'])[:-len('.olean')]
        wanted[(stem+'.lean').casefold()].append(i)
    for filename,owners in wanted.items():
        if len({modules[i]['output'].casefold() for i in owners})>1:
            yield dict(kind='flattened_filename',filename=filename,owners=owners)
    seen_paths,seen_hashes = set(),set()
    # Read only the file map for nonmatches. Scanning unrelated body rows
    # incurred hundreds of thousands of random lookups on large catalogues.
    suffixes = tuple(wanted)
    for label,path,body in db.execute(_PREVIEWS):
        if not path.casefold().endswith(suffixes):
            continue
        name = ntpath.basename(path)
        owners = wanted.get(name.casefold())
        if not owners:
            continue
        hit = db.execute("SELECT digest FROM body WHERE id=? AND format='source'",(body,)).fetchone()
        if not hit:
            continue
        address = hit[0]
        normalized = ntpath.normcase(ntpath.normpath(path))
        h = address.removeprefix('source2:') if address and address.startswith('source2:') else ''
        sha = h if _HASH.fullmatch(h) else None
        if any(ntpath.normcase(ntpath.normpath(modules[i]['path']))==normalized or
               (sha and modules[i]['source_sha256']==sha) for i in owners):
            continue
        if normalized in seen_paths or (sha and (name.casefold(),sha) in seen_hashes):
            continue
        seen_paths.add(normalized)
        if sha:
            seen_hashes.add((name.casefold(),sha))
        yield dict(kind='preview_filename',filename=name,owners=owners,path=path,
                   label=label,source_sha256=sha)


def _spellings(db,modules,limit):
    """Report repeated declaration names even when file destinations differ."""
    seen = defaultdict(list)
    for index, row in enumerate(modules):
        query = """SELECT d.name FROM snapshot s CROSS JOIN file f CROSS JOIN decl d INDEXED BY bybody
            WHERE s.label=? AND s.rev=? AND f.snap=s.id AND f.path=? AND f.marker=?
                AND d.body=f.body AND d.status='loaded'"""
        for name, in db.execute(query, (row['label'],row['revision'],row['path'],row['module'])):
            if not seen[name] or seen[name][-1]!=index:
                seen[name].append(index)
    repeated = sorted(n for n, indexes in seen.items() if len(indexes)>1)
    return dict(count=len(repeated),truncated=len(repeated)>limit,
                sample=[dict(name=n,owners=seen[n]) for n in repeated[:limit]],
                note="Selected modules can export the same Lean name even with distinct filenames. "
                     "Inspect generated helpers, groups and declaration identities before combining them.")


def preflight(db,refs,limit=20):
    """Compare pinned module outputs and stored object hashes without a build."""
    if (type(refs) is not list or not 2<=len(refs)<=32 or
            not all(isinstance(r,str) for r in refs)):
        raise ValueError('Select 2 to 32 active leanrefs')
    if type(limit) is not int or not 1<=limit<=100:
        raise ValueError('Use a limit between 1 and 100')
    own = not db.in_transaction
    if own:
        db.execute('BEGIN')
    try:
        modules = _modules(db,refs)
        coverage,files = _libraries(db,modules)
        count = 0
        collisions = []
        for item in _collisions(modules,files):
            count += 1
            if count<=limit:
                collisions.append(item)
        warnings = []
        for warning in _warnings(db,modules):
            warnings.append(warning)
            if len(warnings)>limit:
                break
        overlap = _spellings(db,modules,limit)
        state = ('conflict' if count else 'review_names' if overlap['count'] else
                 'no_collision_found' if coverage['state']=='complete' else 'incomplete')
        return dict(state=state,selected=len(refs),modules=modules,coverage=coverage,
                    collision_count=count,collisions=collisions,truncated=count>limit,overlap=overlap,
                    warnings=warnings[:limit],warnings_truncated=len(warnings)>limit,
                    note='Owners index modules and object libraries index coverage.libraries, starting at zero. '
                         'Coverage concerns only operator-pinned .olean mappings. It excludes package and '
                         'overlay roots, sidecars, replay and byte checks. Filename warnings alone do not '
                         'establish an import conflict. Check the exact joint imports in Lean.')
    finally:
        if own:
            db.rollback()
