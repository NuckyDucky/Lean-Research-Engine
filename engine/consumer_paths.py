"""Explain a loaded consumer's first dependency edge in one loaded snapshot."""
from collections import deque
from .store import encode


def _walk(start, direct, targets, graph, adjacency, max_nodes, depth):
    # Separate visited sets keep a second route through a different first edge.
    parents = {start: None}
    pending = deque([(start, 0)])
    remaining = targets - {start}
    while pending and remaining:
        name, level = pending.popleft()
        if not level:
            children = direct
        elif name in adjacency:
            children = adjacency[name]
        else:
            children = graph.lookup(name)[1]
        for child in children:
            if child in parents:
                continue
            # BFS order guarantees all earlier discoveries are shortest paths.
            if len(parents) >= max_nodes or level >= depth:
                return parents, True
            parents[child] = name
            remaining.discard(child)
            if not remaining:
                break
            pending.append((child, level + 1))
    return parents, False


def _section(start, direct, required, forbidden, graph, adjacency, max_nodes, depth, limit):
    parents, truncated = _walk(start, direct, required | forbidden, graph, adjacency,
                               max_nodes, depth)
    # Never clip a Lean name or give a partial path as a witness. Keep each
    # sample independently bounded even for large limits and private names.
    sample = []
    budget = 8192
    for name in direct[:limit]:
        budget -= len(encode(name).encode()) + 1
        if budget < 0:
            break
        sample.append(name)
    result = dict(direct_dependencies=sample, direct_count=len(direct),
                  traversal_truncated=truncated, output_truncated=len(sample) < len(direct))
    for key, requested in (("required_paths", required), ("forbidden_paths", forbidden)):
        paths = {}
        budget = 8192
        hits = (requested & parents.keys()) - {start}
        for target in sorted(hits)[:limit]:
            path = []
            name = target
            budget -= len(encode(target).encode()) + 4
            while name is not None:
                budget -= len(encode(name).encode()) + 1
                if budget < 0:
                    break
                path.append(name)
                name = parents[name]
            if budget < 0:
                break
            paths[target] = path[::-1]
        result[key] = paths
        result["output_truncated"] |= len(paths) < len(hits)
    return result


def consumer_paths(root, graph, required, forbidden, max_nodes, depth, limit, *, adjacency=None):
    """Use the same validated direct root, graph and optional adjacency as Audit.audit."""
    if min(max_nodes, depth, limit) < 1:
        raise ValueError("Walk bounds must be positive")
    start = root["name"]
    result = dict(revision=root["rev"])
    types = root["extra"].get("type_dependencies")
    if types is None:
        return dict(result, available=False, note="No consumer type dependency record.")
    deps = graph.lookup(start)[1]
    if not isinstance(types, list) or not set(types).issubset(deps):
        return dict(result, available=False, note="Type record inconsistent with loaded edges.")
    type_names = set(types)
    result.update(available=True, note=(
        "Shortest simple paths by first edge only. Type includes shared type and value "
        "references. All later edges are unrestricted. Bounds apply per class. "
        "Omitted paths do not establish independence."))
    for key, in_type in (("type", True), ("value_only", False)):
        direct = [name for name in deps if (name in type_names) == in_type]
        result[key] = _section(start, direct, set(required), set(forbidden), graph,
                               adjacency if adjacency is not None else {}, max_nodes, depth, limit)
    return result
