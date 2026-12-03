"""Independent construction and coloring checks for multiple C5 probes."""
from itertools import combinations
import json

from probe_compressed_pentagons import compression, coloring


def rows(n, edges):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v
        graph[u].add(v)
        graph[v].add(u)
    return graph


def cycle_edges(vertices):
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def checked_chi(graph, k):
    assert not any(graph[u] & graph[v] for u in range(len(graph)) for v in graph[u])
    assert coloring(graph, k - 1) is None
    witness = coloring(graph, k)
    assert witness is not None
    assert all(witness[u] != witness[v] for u in range(len(graph)) for v in graph[u])
    return [len(graph), sum(map(len, graph)) // 2, k]


def amalgamate(graph, cycles):
    edges = {tuple(sorted((u, v))) for u in range(len(graph)) for v in graph[u]}
    n = len(graph)
    for cycle in cycles:
        states, target = compression(graph, cycle)
        core = {v for v, image in states if image is None}
        state_index = {state: i for i, state in enumerate(states)}
        embedding = {}
        for v in range(len(graph)):
            image = None if v in core else tuple(sorted(graph[v] & core))
            embedding[state_index[(v, image)]] = v
        for i in range(len(states)):
            if i not in embedding:
                embedding[i] = n
                n += 1
        edges.update(tuple(sorted((embedding[i], embedding[j]))) for i in range(len(target))
                     for j in target[i])
    return rows(n, edges)


def separated():
    x = list(range(5))
    y = list(range(5, 10))
    cycle = cycle_edges(x) + cycle_edges(y)
    base = rows(12, cycle + [(0, 10), (10, 11), (11, 5)])
    singles = [checked_chi(compression(base, vertices)[1], 3) for vertices in (x, y)]
    reduced_counts = []
    for swap in (False, True):
        left = x + y if swap else x
        right = x + y if swap else y
        first_right = 10 + len(left)
        edges = list(cycle)
        edges.extend((10 + i, vertex) for i, vertex in enumerate(left))
        edges.extend((first_right + i, vertex) for i, vertex in enumerate(right))
        edges.extend((10 + i, first_right + j) for i, a in enumerate(left)
                     for j, b in enumerate(right) if a != b)
        target = rows(10 + len(left) + len(right), edges)
        reduced_counts.append(checked_chi(target, 4))
    return {"singles": singles, "marked_joint": checked_chi(amalgamate(base, (x, y)), 3),
            "simultaneous_independent_full": reduced_counts}


def equality_chain(m):
    cycles = [list(range(5 * i, 5 * i + 5)) for i in range(m)]
    xs = list(range(5 * m, 6 * m + 1))
    hosts = list(range(6 * m + 1, 7 * m + 1))
    edges = [(xs[0], xs[-1])]
    for i, (cycle, host) in enumerate(zip(cycles, hosts)):
        edges += cycle_edges(cycle) + [(host, cycle[0]), (host, xs[i]), (host, xs[i + 1])]
    base = rows(7 * m + 1, edges)
    full = checked_chi(amalgamate(base, cycles), 4)
    partial = [checked_chi(amalgamate(base, cycles[:i] + cycles[i + 1:]), 3)
               for i in range(m)]
    return {"m": m, "full": full, "all_one_omitted": partial}


if __name__ == "__main__":
    print(json.dumps({"two_cycle_separation": separated(),
                      "equality_chains": [equality_chain(m) for m in (2, 3)]}, indent=2))
