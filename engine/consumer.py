"""Render an open Lean consumer from a computed cut. No proof text or file writes."""
import json
import re

from .what_if import Loaded

_WARNING = ('Imports expose the original theorem and suppliers. After proving a fresh named '
            'replacement, audit full forbidden paths to the original and all selected names, '
            'including dependencies of the assumptions. A type check cannot certify independence.')


def _name(name):
    # No quoted names, syntax fragments, private generated names or numeric components.
    if not isinstance(name, str) or len(name) > 1000 or not re.fullmatch(
            r"[a-zA-Z][a-zA-Z0-9_']*(?:\.[a-zA-Z_][a-zA-Z0-9_']*)*", name):
        raise ValueError('Expected an ordinary public Lean identifier')
    return name

def _render(root, hypotheses, imports, revision):
    levels = []

    def exact_type(item, index):
        # Name universe parameters independently per constant, in declaration order.
        # @ prevents elaboration from inserting implicit and instance arguments.
        us = ['uCut' + str(index) + '_' + str(i) for i in range(len(item['universes']))]
        levels.extend(us)
        item['level_arguments'] = us
        suffix = '.{' + ', '.join(us) + '}' if us else ''
        return 'type_of% (@_root_.' + item['name'] + suffix + ')'

    target = exact_type(root, 0)
    binders = []
    for i, item in enumerate(hypotheses, 1):
        item['binder'] = 'hSupplier' + str(i)
        binders.append('(' + item['binder'] + ' : ' + exact_type(item, i) + ')')
    header = ''.join('import ' + mod + '\n' for mod in imports)
    header += '\n-- Pinned revision ' + revision + '\nset_option autoImplicit false\n'
    if levels:
        header += 'universe ' + ' '.join(levels) + '\n'
    args = '\n    '.join(binders)
    preflight = header + '\n#check (∀ ' + args + ',\n    ' + target + ')\n'
    source = (header + '\n-- ' + _WARNING + '\nexample\n    ' + args + ' :\n    ' + target +
              ' := by\n  -- OPEN: derive the target from the explicit hypotheses.\n  skip\n')
    return source, preflight


def skeleton(db, cut):
    """Consume what_if.evaluate's result inside the same snapshot transaction."""
    case = cut['combined']
    root, label, revision = cut['root'], cut['label'], cut['root_revision']
    selected, active = case['suppliers'], case.get('active_suppliers')
    if (case['status'] != 'computed' or not active or root in selected or not 1 <= len(selected) <= 16
            or len(set(selected)) != len(selected) or active != [s for s in selected if s in active]):
        raise ValueError('Need a computed nontrivial cut with active suppliers distinct from the root')
    for name in [root, *selected]:
        _name(name)
    if not re.fullmatch('[a-f0-9]{64}', revision):
        raise ValueError('Invalid snapshot revision')
    row = db.execute("SELECT meta FROM snapshot WHERE label=? AND rev=? AND origin='environment'",
                     (label, revision)).fetchone()
    if not row:
        raise ValueError('Selected snapshot changed')
    meta = json.loads(row[0])
    imports = [_name(m) for m in meta['imports']]
    graph = Loaded(db, dict(label=label, rev=revision))
    declarations = []
    for name in [root, *active]:
        record = graph.row(name)
        if not record or record['kind'] != 'theorem' or not isinstance(record['universes'], list):
            raise ValueError('Expected a loaded theorem with universe metadata')
        declarations.append(dict(name=name, universes=record['universes'], module=record['module']))
    target, *hypotheses = declarations
    source, preflight = _render(target, hypotheses, imports, revision)
    return dict(source=source, preflight=preflight, target=target, hypotheses=hypotheses,
                manifest=dict(label=label, revision=revision, imports=imports, compiler=meta.get('compiler')),
                warning=_WARNING, kernel_checked=False)
