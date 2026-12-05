"""Check the edgewise five-cycle formula by enumerating simple paths directly."""
from collections import Counter
from itertools import combinations, product
import json


def adjacency(n, edges):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        assert a != b
        neighbors[a].add(b)
        neighbors[b].add(a)
    return neighbors


def verify(graph):
    n = len(graph)
    k = len(graph[0])
    assert all(len(row) == k for row in graph)
    assert all(len(graph[u] & graph[v]) <= 1 for u, v in combinations(range(n), 2))
    r = n - 1 - k * (k - 1)
    defect = [{v for v in range(n) if v != u and not (graph[u] & graph[v])} for u in range(n)]
    assert all(len(row) == r for row in defect)
    total = 0
    edges = 0
    for u, neighbors in enumerate(graph):
        for v in neighbors:
            if v <= u:
                continue
            edges += 1
            paths = [(a, x, b) for a in graph[u] - {v} for x in graph[a] - {u, v}
                     for b in graph[x] & graph[v] - {u, a}]
            opposite = {x for _, x, _ in paths}
            assert len(opposite) == len(paths)
            assert all(x not in (graph[u] | graph[v]) for x in opposite)
            triangles = len(graph[u] & graph[v])
            around = len(defect[u] & graph[u]) + len(defect[v] & graph[v])
            exact = (k * k - 3 * k + 1 - r + len(defect[u] & defect[v])
                     + around - (k - 3) * triangles)
            assert len(paths) == exact, (n, k, u, v, paths, exact)
            assert len(paths) >= 2 * (k - 1) ** 2 - n - max(0, k - 2)
            total += len(paths)
    assert total % 5 == 0
    return edges, total // 5


def all_small():
    counts = Counter()
    for n in range(1, 7):
        pairs = tuple(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            graph = adjacency(n, (e for i, e in enumerate(pairs) if bits & (1 << i)))
            if len({len(s) for s in graph}) == 1 and all(len(graph[u] & graph[v]) <= 1 for u, v in pairs):
                edges, cycles = verify(graph)
                counts.update(graphs=1, edges=edges, pentagons=cycles)
    return dict(counts)


def hoffman_singleton():
    vertices = list(product(range(2), range(5), range(5)))
    edges = []
    for h, i, j in vertices:
        edges.append((vertices.index((h, i, j)), vertices.index((h, i, (j + 1 + h) % 5))))
        if h == 0:
            for b in range(5):
                edges.append((vertices.index((0, i, j)), vertices.index((1, b, (j + i * b) % 5))))
    return adjacency(50, edges)


def plane_incidence(q):
    points = [(1, i, j) for i in range(q) for j in range(q)] + [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    v = len(points)
    edges = ((i, v + j) for i, x in enumerate(points) for j, y in enumerate(points)
             if sum(a*b for a, b in zip(x, y)) % q == 0)
    return adjacency(2*v, edges)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    examples = {'Hoffman-Singleton graph': hoffman_singleton()}
    for q in (2, 3, 5):
        examples[f'projective plane incidence over F_{q}'] = plane_incidence(q)
    # The line graph of the Petersen graph has overlapping pentagons and triangles.
    # The line graph of a cubic graph of girth at least five is quadrilateral-free.
    pairs = list(combinations(range(5), 2))
    petersen_edges = [frozenset((i, j)) for i, j in combinations(range(10), 2) if set(pairs[i]).isdisjoint(pairs[j])]
    examples['line graph of the Petersen graph'] = adjacency(len(petersen_edges), ((i, j) for i, j in combinations(range(len(petersen_edges)), 2) if petersen_edges[i] & petersen_edges[j]))
    report = {'exhaustive_labeled_regular_c4_free_through_six_vertices': all_small(), 'examples': {}}
    for name, graph in examples.items():
        edges, pentagons = verify(graph)
        report['examples'][name] = dict(vertices=len(graph), degree=len(graph[0]), edges=edges, pentagons=pentagons)
    print(json.dumps(report, indent=2))
