"""Read only declarations loaded in one snapshot. Unknown edges stay unknown."""
import json
from functools import lru_cache
from .impact import analyze


class Loaded:
    def __init__(self, db, root):
        self.db = db
        self.label = root['label']
        self.rev = root['rev']
        self.row = lru_cache(maxsize=2048)(self._read)

    def _read(self, name):
        matches = self.db.execute("""
            SELECT d.kind, f.marker, json_extract(d.extra,'$.dependencies'),
                   json_extract(d.extra,'$.type_dependencies'), json_extract(d.extra,'$.universes')
            FROM decl d JOIN file f ON f.body=d.body JOIN snapshot s ON s.id=f.snap
            WHERE d.name=? AND d.status='loaded' AND s.label=? AND s.rev=?
              AND s.origin='environment' LIMIT 2""", (name, self.label, self.rev)).fetchall()
        if len(matches) != 1:
            return None
        kind, module, deps, types, levels = matches[0]
        return dict(kind=kind, module=module, dependencies=json.loads(deps) if deps else None,
                    types=json.loads(types) if types else None, universes=json.loads(levels) if levels else None)

    def lookup(self, name):
        row = self.row(name)
        if row and row['dependencies'] is not None:
            return row['kind'], row['dependencies']

    def owner(self, name):
        row = self.row(name)
        return row['module'] if row else None


def evaluate(db, root, scope, suppliers, prefix, limit):
    if root['status'] != 'loaded' or scope != 'full' or not prefix:
        raise ValueError('Select a loaded root, scope=full and module_prefix')
    graph = Loaded(db, root)

    def dependencies(name):
        item = graph.lookup(name)
        return item[1] if item else None

    def types(name):
        row = graph.row(name)
        return row['types'] if row and row['kind'] == 'theorem' else None

    result = analyze(root['name'], suppliers, prefix, graph.owner, dependencies, types, limit=limit)
    return dict(result, scope=scope, label=graph.label, root_revision=graph.rev,
                graph_source='loaded_snapshot', analysis='hypothetical_supplier_impact',
                kernel_checked=False)
