"""Check the literal finite cover quantifiers on a neighborhood extension and each reverse base."""

import json
from itertools import combinations
from pathlib import Path


def proper_colorings(graph, palette):
    assignment = [-1] * len(graph)
    order = sorted(range(len(graph)), key=lambda v: -len(graph[v]))

    def visit(i):
        if i == len(order):
            yield tuple(assignment)
            return
        vertex = order[i]
        forbidden = {assignment[w] for w in graph[vertex]}
        for color in range(palette):
            if color not in forbidden:
                assignment[vertex] = color
                yield from visit(i + 1)
        assignment[vertex] = -1

    yield from visit(0)


def chromatic_number(graph):
    return next(q for q in range(len(graph) + 1) if next(proper_colorings(graph, q), None) is not None)


def triangle_free(graph):
    return all(not (neighbors & graph[w]) for neighbors in graph for w in neighbors)


def graph_on(n, edges):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def tau(graph, palette):
    vertices = set(range(len(graph)))
    # Passing to maximal sets preserves independence and every positive hit requirement.
    candidates = []
    for size in range(len(graph) + 1):
        for candidate in combinations(vertices, size):
            members = set(candidate)
            if all(members.isdisjoint(graph[v]) for v in members) and all(
                members & graph[w] for w in vertices - members
            ):
                candidates.append(members)
    colors = set(range(palette))
    requirements = [(paint, colors - {a}) for paint in proper_colorings(graph, palette) for a in colors]
    target = (1 << len(requirements)) - 1
    hits = [
        sum(1 << i for i, (paint, required) in enumerate(requirements)
            if required <= {paint[v] for v in independent})
        for independent in candidates
    ]
    for size in range(len(candidates) + 1):
        for family in combinations(range(len(candidates)), size):
            covered = 0
            for i in family:
                covered |= hits[i]
            if covered == target:
                return size
    raise ValueError("No cover for this graph and palette")


def full_neighborhood_extension(graph):
    n = len(graph)
    edges = {(u, v) for u, neighbors in enumerate(graph) for v in neighbors if u < v}
    edges.update((n + u, v) for u, neighbors in enumerate(graph) for v in neighbors)
    edges.update((n + u, 2 * n) for u in range(n))
    return graph_on(2 * n + 1, edges)


def reverse_bases(graph, palette):
    result = []
    for apex, neighbors in enumerate(graph):
        originals = sorted(set(range(len(graph))) - neighbors - {apex})
        base = graph_on(len(originals), ((i, j) for i, j in combinations(range(len(originals)), 2)
                                         if originals[j] in graph[originals[i]]))
        size = tau(base, palette)
        result.append({"apex": apex, "degree": len(neighbors), "base_order": len(base),
                       "base_chromatic": chromatic_number(base), "tau": size,
                       "base_cost": len(base) + size})
    return result


if __name__ == "__main__":
    k2 = graph_on(2, [(0, 1)])
    c5 = full_neighborhood_extension(k2)
    level4 = full_neighborhood_extension(c5)
    assert [chromatic_number(g) for g in (k2, c5, level4)] == [2, 3, 4]
    assert all(triangle_free(g) for g in (k2, c5, level4))
    pairs = [(c5, 2), (level4, 3)]
    checks = {str(len(graph)): reverse_bases(graph, q) for graph, q in pairs}
    for graph, q in pairs:
        for row in checks[str(len(graph))]:
            assert row["base_chromatic"] == q
            assert row["base_cost"] == len(graph) - 1
            assert row["degree"] == row["tau"]
    assert {(r["base_order"], r["tau"]) for r in checks["11"]} == {(5, 5), (6, 4), (7, 3)}
    witness = {"vertices": [2, 5, 11], "triangle_free": True, "chromatic_numbers": [2, 3, 4],
               "tau_K1_1": tau(graph_on(1, []), 1), "tau_K2_2": tau(k2, 2),
               "tau_C5_3": tau(c5, 3), "reverse_bases": checks}
    path = Path(__file__).with_name("SMALL_MODEL_CHECKS.json")
    path.write_text(json.dumps(witness, indent=2) + "\n")
