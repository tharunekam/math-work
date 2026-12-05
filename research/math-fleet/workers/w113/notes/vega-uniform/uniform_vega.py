"""Exact checks for equal-weight Vega sparse halves. Standard library only."""
from itertools import combinations
import json
from math import comb


def adjacent(d, x, y):
    core = 3 * d - 1
    if x < core and y < core:
        return d <= (y - x) % core <= 2 * d - 1
    if y < core:
        return adjacent(d, y, x)
    if x < core:
        t = y - core
        return t in ((0, 3) if x < d else (1, 4) if x < 2*d else (2, 5))
    a, b = x - core, y - core
    if a < 6 and b < 6:
        return (a + 1) % 6 == b or (b + 1) % 6 == a
    return (a == 6 and b in (0, 2, 4, 7)
            or b == 6 and a in (0, 2, 4, 7)
            or a == 7 and b in (1, 3, 5, 6)
            or b == 7 and a in (1, 3, 5, 6))


def certificate(d):
    core, n = 3*d - 1, 3*d + 7
    z = [max(0, min(2, 3*d + 1 - 2*p)) for p in range(core)]
    z += [2 if t in (2, 5, 6) else 0 for t in range(8)]
    support = [i for i in range(n) if z[i]]
    assert sum(z) == n
    assert all(0 <= a <= 2 for a in z)
    terms = [0, 0, 0]
    for x, y in combinations(support, 2):
        if adjacent(d, x, y):
            terms[int(x >= core) + int(y >= core)] += z[x] * z[y]
    half_edges = sum(terms)
    assert terms[1:] == [0, 4]
    assert 2 * half_edges == d*d + 4*d + 11 + int(d % 2 == 0)
    assert 169 * half_edges <= 12 * n*n
    assert (169 * half_edges == 12 * n*n) == (d == 2)
    return {'d': d, 'n': n, 'doubled_occupancy_sum': sum(z),
            'core_cross_exterior_doubled_edge_counts': terms,
            'undirected_density_numerator': half_edges,
            'undirected_density_denominator': 4*n*n}


def base():
    n = 13
    vertices = range(n)
    edges = [(x, y) for x, y in combinations(vertices, 2) if adjacent(2, x, y)]
    graph = [sum(1 << v for v in vertices if adjacent(2, i, v)) for i in vertices]
    independent = [0] * (n + 1)
    for mask in range(1 << n):
        if all(not (mask >> i & 1 and mask & graph[i]) for i in vertices):
            independent[mask.bit_count()] += 1
    assert independent[:6] == [1, 13, 50, 72, 37, 4] and sum(independent[6:]) == 0
    histogram = {}
    for full in combinations(vertices, 6):
        mask = sum(1 << i for i in full)
        whole = sum(bool(mask >> x & 1 and mask >> y & 1) for x, y in edges)
        for pivot in vertices:
            if mask >> pivot & 1:
                continue
            value = 4*whole + 2*(mask & graph[pivot]).bit_count()
            histogram[value] = histogram.get(value, 0) + 1
    assert min(histogram) == 12 and sum(histogram.values()) == comb(13, 6) * 7 == 12012
    assert len(edges) == 28 and min(m.bit_count() for m in graph) == 4
    return {'edge_count': len(edges), 'degree_sequence': [g.bit_count() for g in graph],
            'independent_set_size_distribution': independent[:6],
            'endpoint_undirected_edge_histogram': dict(sorted(histogram.items())),
            'endpoints': sum(histogram.values()), 'minimum_doubled_half_edges': min(histogram)}


if __name__ == '__main__':
    values = [certificate(d) for d in range(2, 101)]
    print(json.dumps({'base': base(), 'indices_tested': len(values),
                      'tested_index_range': [2, 100], 'first_six': values[:6],
                      'last': values[-1]}, indent=2))
