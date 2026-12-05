"""Replay the signed simplicial wedge on two published 23-tetrahedron cores.

Run with the Python standard library, passing cores23.jsonl from the adjacent
stellar-coarse directory (commit 35e505a8).
"""
import collections
import json
from pathlib import Path
import sys


def vertices(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def wedge(facets, old_rows, t):
    # The split vertex is 0. Its copies are first in the new order.
    copies = (1 << t) - 1
    new = []
    pivot_rows = []
    for face in facets:
        rest = (face >> 1) << t
        if face & 1:
            new.append(rest | copies)
        else:
            new.extend(rest | (copies ^ (1 << i)) for i in range(t))
            for i in range(1, t):
                pivot_rows.append(rest | (copies ^ 1 ^ (1 << i)))
    for row in old_rows:
        rest = (row >> 1) << t
        pivot_rows.append(rest | (copies if row & 1 else copies ^ 1))
    return new, pivot_rows


def incidences(facets):
    cofaces = collections.defaultdict(dict)
    for j, face in enumerate(facets):
        for i, vertex in enumerate(vertices(face)):
            cofaces[face ^ (1 << vertex)][j] = (-1) ** i
    return cofaces


def rank(rows, width, prime):
    a = [row.copy() for row in rows]
    used = 0
    for j in range(width):
        pivot = next((i for i in range(used, len(a)) if a[i][j] % prime), None)
        if pivot is None:
            continue
        a[used], a[pivot] = a[pivot], a[used]
        u = pow(a[used][j] % prime, -1, prime)
        for i in range(used + 1, len(a)):
            c = a[i][j] * u % prime
            if c:
                a[i][j:] = [(s-c*v) % prime for s, v in zip(a[i][j:], a[used][j:])]
        used += 1
    return used


def determinant(matrix):
    a = [row.copy() for row in matrix]
    sign, divisor = 1, 1
    for j in range(len(a) - 1):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign *= -1
        for i in range(j+1, len(a)):
            for q in range(j+1, len(a)):
                num = a[j][j] * a[i][q] - a[i][j] * a[j][q]
                assert num % divisor == 0
                a[i][q] = num // divisor
        divisor = a[j][j]
    return sign * a[-1][-1]


def check(record, t, slope):
    faces, pivots = wedge(record["top_simplices"], record.get("selected_ridges", []), t)
    k = t+3
    assert len(faces) == 23+slope*(k-4) == len(set(faces))
    assert all(face.bit_count() == k for face in faces)
    table = incidences(faces)
    assert min(map(len, table.values())) >= 2
    width = len(faces)
    vector = lambda row: [table[row].get(j, 0) for j in range(width)]
    rows = [vector(r) for r in table]
    ranks = [rank(rows, width, p) for p in (2, 3)]
    assert ranks == [width, width-(slope == 8)]
    det = None
    if "selected_ridges" in record:
        assert len(set(pivots)) == len(pivots) == width
        det = determinant([vector(r) for r in pivots])
        assert abs(det) == 1
    return dict(k=k, vertices=7+t, facets=width, min_ridge_degree=min(map(len, table.values())),
                rank_mod_2=ranks[0], rank_mod_3=ranks[1], determinant=det)


if __name__ == "__main__":
    records = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines() if line.strip()]
    for name, rec, slope in [("three-torsion", records[0], 8), ("integral-unit", records[2], 9)]:
        print(json.dumps({name: [check(rec, t, slope) for t in (1, 2, 3, 5, 8)]}, sort_keys=True))
