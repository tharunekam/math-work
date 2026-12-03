"""Independent finite review via independent sets and residual bipartiteness."""
import json
from pathlib import Path
from itertools import combinations

from probe_compressed_pentagons import coloring, compression


def rows(n, edges):
    return [set(v for v in range(n) if tuple(sorted((u, v))) in edges) for u in range(n)]


def independent_subsets(graph, vertex=0, chosen=frozenset()):
    if vertex == len(graph):
        yield chosen
        return
    yield from independent_subsets(graph, vertex + 1, chosen)
    if not chosen.intersection(graph[vertex]):
        yield from independent_subsets(graph, vertex + 1, chosen | {vertex})


def bipartite(graph, omitted):
    sides = {}
    for u in set(range(len(graph))) - omitted:
        if u in sides:
            continue
        sides[u] = 0
        stack = [u]
        while stack:
            v = stack.pop()
            for w in graph[v] - omitted:
                if w in sides:
                    if sides[w] == sides[v]:
                        return False
                else:
                    sides[w] = 1 - sides[v]
                    stack.append(w)
    return True


def mycielski(graph):
    n = len(graph)
    result = [set(row) | {n + v for v in row} for row in graph]
    result += [set(row) | {2 * n} for row in graph]
    result.append(set(range(n, 2 * n)))
    return result


def proper(graph, palette, witness):
    return (len(witness) == len(graph) and all(color in range(palette) for color in witness)
            and all(witness[u] != witness[v] for u, row in enumerate(graph) for v in row))


def review():
    directory = Path(__file__).parent
    src = json.loads((directory.parent / "critical/critical_witness_planted.json").read_text())
    edges = {tuple(sorted(edge)) for edge in src["edges"]}
    graph = rows(src["n"], edges)
    assert len(graph) == 18 and len(edges) == 39
    assert not any(graph[u] & graph[v] for u, v in edges)
    all_sets = list(independent_subsets(graph))
    residual_bipartite = sum(bipartite(graph, choice) for choice in all_sets)
    assert residual_bipartite == 0
    for deleted, cert in enumerate(src["delete_vertex_3colorings"]):
        assert len(cert) == 18 and cert[deleted] == -1
        assert all(cert[v] in range(3) for v in range(18) if v != deleted)
        assert all(cert[u] != cert[v] for u, v in edges if deleted not in (u, v))
        assert any(bipartite(graph, choice | {deleted}) for choice in all_sets)
    assert len(src["delete_vertex_3colorings"]) == 18
    assert proper(graph, 4, coloring(graph, 4))
    cycle = tuple(range(5))
    cycle_graph = [set(row) & set(cycle) for row in graph[:5]]
    double = mycielski(mycielski(cycle_graph))
    states, target = compression(graph, cycle)
    index = {(v, frozenset(image or ()) & set(cycle)): i
             for i, (v, image) in enumerate(states)}
    assert len(index) == len(states)
    pointed = [index[(v, frozenset())] for v in cycle]
    def shadows(v):
        return [index[(v, frozenset(cycle_graph[i]))] for i in cycle]
    pointed += shadows(5) + [index[(8, frozenset())]] + shadows(6) + shadows(7)
    pointed += [index[(9, frozenset())], index[(10, frozenset())]]
    assert len(set(pointed)) == 23
    every_pair = list(combinations(range(23), 2))
    assert all((v in double[u]) == (pointed[v] in target[pointed[u]]) for u, v in every_pair)
    assert not any(target[u] & target[v] for u, row in enumerate(target) for v in row)
    assert proper(target, 5, coloring(target, 5))
    counts = {
        "base_vertices": len(graph),
        "base_edges": len(edges),
        "base_independent_sets_checked": len(all_sets),
        "independent_sets_with_bipartite_complement": residual_bipartite,
        "vertex_deletions_independently_three_colorable": 18,
        "target_vertices": len(target),
        "target_edges": sum(map(len, target)) // 2,
        "induced_double_mycielski_pairs_checked": len(every_pair),
        "induced_double_mycielski_edges": sum(map(len, double)) // 2,
        "five_coloring_edge_check": True,
    }
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    review()
