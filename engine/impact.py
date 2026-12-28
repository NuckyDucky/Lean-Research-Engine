"""What would remain reachable if selected theorem bodies were supplied as hypotheses?"""
from collections import deque
from itertools import combinations

def _check(root, suppliers, prefix, limit):
    if (not isinstance(suppliers, (list, tuple)) or not 1 <= len(suppliers) <= 16
            or not all(isinstance(n, str) and 0 < len(n) <= 2000 and not any(c in n for c in "\r\n\t")
                       for n in (root, *suppliers)) or len(set(suppliers)) != len(suppliers)):
        raise ValueError("Expected a root and 1–16 distinct, fully qualified supplier names")
    if not isinstance(prefix, str) or not prefix.strip() or len(prefix) > 250:
        raise ValueError("Expected a nonempty owner module prefix")
    if type(limit) is not int or not 1 <= limit <= 100:
        raise ValueError("Expected sample limit 1–100")


def analyze(root, suppliers, module_prefix, owner, dependencies, type_dependencies,
            *, residents=(), limit=10):
    """Callbacks take a name. Return None for any unverified supplier type.

    All ordinary edges and all type edges must refer to this same graph.
    Build the union anew at each cut. This preserves bypasses and allows a
    nested supplier to be reached through the type of an outer supplier.
    """
    _check(root, suppliers, module_prefix, limit)
    residents = set(residents)
    if root in residents:
        raise ValueError("Root is already resident upstream")
    adjacency = {}
    owners = {}
    pending = [root]
    discovered = {root}
    total = 0
    for n in pending:
        deps = dependencies(n)
        if deps is None:
            raise ValueError("Incomplete dependency graph at " + n)
        adjacency[n] = tuple(deps)
        owners[n] = owner(n)
        total += len(adjacency[n])
        if total > 8_000_000 or len(pending) > 400_000:
            raise ValueError("Impact graph exceeds traversal budget")
        for child in adjacency[n]:
            if child not in residents and child not in discovered:
                discovered.add(child)
                pending.append(child)
    matches = {n for n, module in owners.items() if module.startswith(module_prefix)}
    evidence = {}
    types = {}
    for n in suppliers:
        if n not in discovered:
            evidence[n] = dict(status="not_reached")
            continue
        direct = type_dependencies(n)
        types[n] = None if direct is None else tuple(direct)
        if types[n] is not None and not set(types[n]).issubset(adjacency[n]):
            raise ValueError("Supplier type references edges outside the pinned body: " + n)
        evidence[n] = dict(status="unknown" if types[n] is None else "verified",
                           module=owners[n], type_edges=None if types[n] is None else len(types[n]))

    def walk(start, cuts):
        # BFS in two layers. A name reached without a cut may also have a
        # shortest retained-type witness. Count it only once in the union.
        parents = ({start: None}, {})
        queue = deque([(start, False)])
        complete = True
        while queue:
            here = queue.popleft()
            n, typed = here
            cut = n in cuts
            outgoing = types[n] if cut else adjacency[n]
            if outgoing is None:
                complete = False
                continue  # finish the independent stop-at-name diagnostic
            layer = typed or cut
            reached = parents[layer]
            for child in outgoing:
                if child not in residents and child not in reached:
                    reached[child] = here
                    queue.append((child, layer))
        return parents, complete

    def witness(parents, cuts, typed):
        # Insertion order is nondecreasing distance, even across layers.
        end = next((n for n in parents[typed] if n in matches and (typed or n not in cuts)), None)
        if end is None:
            return None
        path = []
        here = (end, typed)
        while here is not None:
            n, layer = here
            path.append(n)
            here = parents[layer][n]
        path.reverse()
        offsets = [i for i, source in enumerate(path[:-1]) if source in cuts]
        # Offsets and distance always refer to the complete path. A null
        # middle element denotes omitted steps, never an inferred edge.
        long = len(path) > 32
        return dict(path=path[:16]+[None]+path[-16:] if long else path,
                    distance=len(path)-1, module=owners[end], type_edges=offsets,
                    truncated=long, restored_by_types=end not in parents[0])

    def counts(nodes):
        selected = matches.intersection(nodes)
        return dict(reachable=len(nodes), prefix_names=len(selected),
                    prefix_modules=len({owners[n] for n in selected}))

    for n in suppliers:
        if n in discovered:
            parents, _ = walk(n, set())
            evidence[n]["beneath"] = counts(parents[0])
            del parents

    def contributes(n, retained):
        # Called only when all cuts are active. Removing this one cut can
        # restore names only via its ordinary edges leaving the retained
        # set. No other cut lies outside it. Stop at a re-entry, since
        # any subsequent exit would have to pass through n again.
        seen = set()
        todo = list(adjacency[n])
        while todo:
            x = todo.pop()
            if x in retained or x in residents or x in seen:
                continue
            if x in matches:
                return True
            seen.add(x)
            todo.extend(adjacency[x])
        return False

    def scenario(names):
        cuts = set(names)
        parents, complete = walk(root, cuts)
        stopped = parents[0].keys()
        out = dict(suppliers=list(names), stop_at_name=counts(stopped),
                   not_reached_suppliers=[n for n in names if n not in discovered])
        if not complete:
            return dict(out, status="unknown", retaining_types=None, removed_prefix_names=None,
                        reduction=None, active_suppliers=None, active_hypotheses=None,
                        shadowed_suppliers=None, surviving_paths=None, nonredundant=None)
        retained = stopped | parents[1].keys()
        active = [n for n in names if n in retained]
        removed = matches.difference(retained)
        nonredundant = (bool(removed) and len(active) == len(names)
                        and (len(names) == 1 or all(contributes(n, retained) for n in names)))
        out.update(status="computed", retaining_types=counts(retained),
                   active_suppliers=active, active_hypotheses=len(active),
                   shadowed_suppliers=[n for n in names if n in discovered and n not in retained],
                   nonredundant=nonredundant,
                   surviving_paths=dict(via_type=witness(parents, cuts, True),
                                        bypass=witness(parents, cuts, False)),
                   removed_prefix_names=len(removed), reduction=len(discovered) - len(retained),
                   restored_by_types=len(retained)-len(stopped),
                   restored_prefix_names=len(matches)-len(removed)-out["stop_at_name"]["prefix_names"],
                   removed_sample=sorted(removed)[:limit])
        return out

    exhaustive = len(suppliers) <= 5
    sizes = range(len(suppliers)+1) if exhaustive else (1, len(suppliers))
    cases = [scenario(names) for k in sizes for names in combinations(suppliers, k)]
    singles = [row for row in cases if len(row["suppliers"]) == 1]
    singles.sort(key=lambda row: (row["status"] != "computed", -(row["removed_prefix_names"] or 0),
                                  -(row["reduction"] or 0), row["suppliers"]))
    costs = [dict(suppliers=row["suppliers"], active_hypotheses=row["active_hypotheses"],
                  remaining_prefix_names=row["retaining_types"]["prefix_names"],
                  remaining_reachable=row["retaining_types"]["reachable"])
             for row in cases if row["nonredundant"]]
    costs.sort(key=lambda row: (row["active_hypotheses"], row["remaining_prefix_names"],
                                row["remaining_reachable"], row["suppliers"]))
    return dict(root=root, module_prefix=module_prefix, baseline=counts(discovered),
                ranking=singles, combined=cases[-1], type_evidence=evidence,
                cost_ranking=costs,
                cost_basis="One unit per active hypothesis. Only evaluated sets where removing any "
                           "cut restores a prefix name qualify. Proof effort remains unknown.",
                exhaustive=exhaustive, subsets=cases if exhaustive else [])


class _Replay:
    """Column 5 is the project dependency set. Column 6 is its type-only subset."""
    def __init__(self, raw, resident):
        self.rows = {}
        self.names = []
        for line in raw.split(b"\n"):
            if not line:
                continue
            mod, name, theorem, skip, deps, types = line.split(b"\t")
            name = name.decode()
            if (not mod or not name or name in self.rows or theorem not in (b"true", b"false")
                    or skip not in (b"true", b"false")):
                raise ValueError("Invalid replay graph row")
            self.names.append(name)
            self.rows[name] = (mod.decode(), theorem == b"true", skip == b"true", deps, types)
        self.residents = set(resident.decode().splitlines())
        if not self.residents <= self.rows.keys():
            raise ValueError("Unrecognized resident declaration")

    def owner(self, name):
        return self.rows[name][0]

    def _refs(self, raw):
        ids = tuple(map(int, raw.split(b","))) if raw else ()
        if any(i < 0 or i >= len(self.names) for i in ids):
            raise ValueError("Invalid replay edge")
        return tuple(self.names[i] for i in ids)

    def dependencies(self, name):
        return self._refs(self.rows[name][3])

    def types(self, name):
        _, theorem, skip, _, types = self.rows[name]
        return self._refs(types) if theorem and not skip else None
