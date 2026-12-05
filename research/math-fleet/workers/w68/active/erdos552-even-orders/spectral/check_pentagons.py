"""Independently count simple pentagons at every edge of C4-free graphs."""
import json
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path


def enumerate_pentagons(neighbors):
    """Walk each undirected 5-cycle once, starting at its least vertex."""
    counts = {(u, v): 0 for u, row in enumerate(neighbors) for v in row if u < v}

    def visit(path):
        start, tail = path[0], path[-1]
        if len(path) == 5:
            if start in neighbors[tail] and path[1] < tail:
                for u, v in zip(path, path[1:] + [start]):
                    counts[min(u, v), max(u, v)] += 1
            return
        for v in neighbors[tail]:
            if v > start and v not in path:
                visit(path + [v])

    for u in range(len(neighbors)):
        visit([u])
    return counts


def check(n, edges, totals):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n and v not in neighbors[u]
        neighbors[u].add(v)
        neighbors[v].add(u)
    leave = [set() for _ in range(n)]
    for u, v in combinations(range(n), 2):
        common = neighbors[u] & neighbors[v]
        if len(common) > 1:
            return False
        if not common:
            leave[u].add(v)
            leave[v].add(u)
    triangle_edges = [sum(bool(row & neighbors[a]) for a in row) for row in neighbors]
    assert all(t % 2 == 0 for t in triangle_edges)
    counts = enumerate_pentagons(neighbors)
    total = sum(counts.values())
    assert total % 5 == 0
    totals["graphs"] += 1
    totals["edges"] += len(counts)
    totals["pentagons"] += total // 5
    for (u, v), actual in counts.items():
        incident = neighbors[u] & neighbors[v]
        correction = sum(len(neighbors[w]) - 3 for w in incident)
        predicted = (n - len(leave[u]) - len(leave[v]) + len(leave[u] & leave[v])
                     - triangle_edges[u] - triangle_edges[v] - correction)
        assert predicted == actual, (n, u, v, actual, predicted, sorted(edges))
        if correction:
            totals["edges_exposing_triangle_degree_term"] += 1
        if leave[u] & leave[v]:
            totals["edges_exposing_leave_codegree_term"] += 1
    if len({len(row) for row in neighbors}) == 1 and n:
        k = len(neighbors[0])
        triangles = sum(triangle_edges) // 6
        degree = n - 1 - k * (k - 1)
        assert all(len(row) == degree for row in leave)
        expected = (len(counts) * (2 * (k * (k - 1) + 1) - n)
                    + sum(len(leave[u] & leave[v]) for u, v in counts)
                    - 9 * (k - 1) * triangles)
        assert total == expected
        totals["regular_graphs"] += 1
    return True


def main():
    parser = ArgumentParser()
    parser.add_argument("--witnesses", type=Path, default=Path(__file__).resolve().parents[1] / "regular/witnesses")
    args = parser.parse_args()
    keys = ["graphs", "edges", "pentagons", "regular_graphs",
            "edges_exposing_triangle_degree_term", "edges_exposing_leave_codegree_term"]
    exhaustive = dict.fromkeys(keys, 0)
    candidates = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [pair for i, pair in enumerate(pairs) if mask & (1 << i)]
            check(n, edges, exhaustive)
            candidates += 1
    witnesses = dict.fromkeys(keys, 0)
    for n in range(15, 30):
        edges = json.loads((args.witnesses / f"{n}.json").read_text())
        assert check(n, edges, witnesses)
        for modulus in (3, 5):
            for offset in range(modulus):
                section = [edge for i, edge in enumerate(edges) if i % modulus != offset]
                assert check(n, section, witnesses)
    assert exhaustive["edges_exposing_triangle_degree_term"] > 0
    assert exhaustive["edges_exposing_leave_codegree_term"] > 0
    print(json.dumps({"exhaustive_orders": [0, 6], "labelled_graphs_examined": candidates,
                      "exhaustive_c4_free": exhaustive, "degree_four_witnesses_and_subgraphs": witnesses},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
