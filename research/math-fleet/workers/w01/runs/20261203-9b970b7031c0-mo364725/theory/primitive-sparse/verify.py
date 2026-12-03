"""Exact, deterministic DKM two-base construction. No search through complexes."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def parity(vertices):
    return (-1) ** sum(a > b for a, b in combinations(vertices, 2))


def oriented_boundary(tri):
    for k in range(3):
        edge = tri[:k] + tri[k + 1:]
        yield tuple(sorted(edge)), (-1) ** k * parity(edge)


def faces():
    triangles = []
    types = []
    coeffs = []

    def add(tri, kind, weight):
        assert len(set(tri)) == 3
        triangles.append(tuple(tri))
        types.append(kind)
        coeffs.append(weight)

    def disk(d, base, stem, coefficient):
        ring = [f'{stem}{i:02}' for i in range(3 * d)]
        for i in range(3 * d):
            j = i % 3
            l = (i + 1) % len(ring)
            add([base[j], base[(j + 1) % 3], ring[l]], stem, coefficient)
            add([base[j], ring[l], ring[i]], stem, coefficient)
            add([f'{stem}tip', ring[i], ring[l]], stem, coefficient)

    a = ['a0', 'a1', 'a2']
    b = ['b0', 'b1', 'b2']
    disk(2, a, 'x', 3)
    disk(3, b, 'y', -2)
    for i in range(3):
        j = (i + 1) % 3
        add([a[i], a[j], b[j]], 'annulus', -6)
        add([a[i], b[j], b[i]], 'annulus', -6)
    assert len(set(tuple(sorted(tri)) for tri in triangles)) == len(triangles)
    return triangles, types, coeffs


def fundamental_chart(tris):
    edge_set = sorted({e for t in tris for e, _ in oriented_boundary(t)})
    vertices = sorted({v for t in tris for v in t})
    parent = {v: v for v in vertices}

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    tree = []
    other = []
    for a, b in edge_set:
        x, y = root(a), root(b)
        if x == y:
            other.append((a, b))
        else:
            tree.append((a, b))
            parent[x] = y
    assert len(tree) == len(vertices) - 1
    return vertices, tree, other


def determinant(matrix):
    m = [r[:] for r in matrix]
    n = len(m)
    assert all(len(r) == n for r in m)
    sign = 1
    previous = 1
    for k in range(n - 1):
        if not m[k][k]:
            pivot_row = next((i for i in range(k + 1, n) if m[i][k]), None)
            if pivot_row is None:
                return 0
            m[k], m[pivot_row] = m[pivot_row], m[k]
            sign *= -1
        pivot = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = m[i][j] * pivot - m[i][k] * m[k][j]
                m[i][j], remainder = divmod(numerator, previous)
                assert not remainder
        previous = pivot
    return sign * m[-1][-1]


def main():
    tris, types, z = faces()
    vertices, tree, edges = fundamental_chart(tris)
    boundaries = [dict(oriented_boundary(t)) for t in tris]
    all_edges = tree + edges
    assert all(sum(z[i] * r.get(e, 0) for i, r in enumerate(boundaries)) == 0
               for e in all_edges)
    matrix = [[r.get(e, 0) for e in edges] for r in boundaries]
    assert len(matrix) == len(edges) + 1
    entries = {v for r in matrix for v in r}
    assert entries == {-1, 0, 1}
    column_support = [{i for i, r in enumerate(matrix) if r[j]}
                      for j in range(len(edges))]
    overlap = max(len(x & y) for x, y in combinations(column_support, 2))
    assert overlap == 1
    valences = [len(x) for x in column_support]
    assert max(valences) == 4
    signed_minors = [determinant(matrix[:i] + matrix[i + 1:])
                     for i in range(len(matrix))]
    assert [abs(v) for v in signed_minors] == [abs(v) for v in z]
    from math import gcd
    assert gcd(*signed_minors) == 1
    data = {
        'object': 'transpose of integral 2-boundary in graph-cycle coordinates',
        'dimensions': [len(matrix), len(edges)],
        'face_vector': [len(vertices), len(all_edges), len(tris)],
        'triangles_oriented': tris,
        'triangle_types': types,
        'primitive_integral_2_cycle': z,
        'graph_tree_edges': tree,
        'columns_non_tree_edges': edges,
        'row_sparse_entries_column_index_and_sign':
            [[[j, v] for j, v in enumerate(r) if v] for r in matrix],
        'signed_maximal_minors_in_deleted_triangle_order': signed_minors,
        'absolute_maximal_minor_histogram': dict(sorted(Counter(map(abs, signed_minors)).items())),
        'column_support_histogram': dict(sorted(Counter(valences).items())),
        'max_pairwise_column_support_intersection': overlap,
        'row_support_histogram': dict(sorted(Counter(sum(x != 0 for x in r) for r in matrix).items())),
        'maximal_minor_gcd': gcd(*signed_minors),
        'actual_top_boundary_of_three_dimensional_complex': False,
    }
    out = Path(__file__).with_name('certificate.json')
    out.write_text(json.dumps(data, separators=(',', ':')) + '\n')
    print(json.dumps({key: data[key] for key in (
        'dimensions', 'face_vector', 'absolute_maximal_minor_histogram',
        'column_support_histogram', 'max_pairwise_column_support_intersection',
        'row_support_histogram', 'maximal_minor_gcd')}))


if __name__ == '__main__':
    main()
