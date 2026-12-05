"""A 28-facet binary-independent closed carrier on C7 and one further vertex.

Use only exact integer arithmetic. Run with Python 3.8 or newer.
"""
from itertools import combinations
from collections import Counter


def echelon(rows, prime):
    basis = {}
    selected = []
    for i, original in enumerate(rows):
        row = [a % prime for a in original]
        for j in range(len(row)):
            a = row[j]
            if a == 0:
                continue
            if j not in basis:
                basis[j] = [b * pow(a, -1, prime) % prime for b in row]
                selected.append(i)
                break
            row = [(x - a*y) % prime for x, y in zip(row, basis[j])]
    return selected, basis


def determinant(rows):
    a = [r[:] for r in rows]
    previous = sign = 1
    for j in range(len(a)-1):
        pivot = next(i for i in range(j, len(a)) if a[i][j])
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j+1, len(a)):
            for h in range(j+1, len(a)):
                value = a[j][j]*a[i][h] - a[i][j]*a[j][h]
                assert value % previous == 0
                a[i][h] = value // previous
        previous = a[j][j]
    return sign*a[-1][-1]


ground = set(range(8))
triples = {tuple(sorted((i, (i+1)%7, (i+d)%7)))
           for i in range(7) for d in (2, 4)}
triples.update((i, j, 7) for i, j in combinations(range(7), 2)
               if (i-j)%7 not in (1, 6))
facets = sorted(tuple(sorted(ground.difference(t))) for t in triples)
assert len(facets) == 28 and all(len(f) == 5 for f in facets)
ridges = sorted({r for f in facets for r in combinations(f, 4)})
boundary = [[(-1)**f.index(next(iter(set(f)-set(r)))) if set(r)<=set(f) else 0
             for f in facets] for r in ridges]
degrees = Counter(sum(map(abs,r)) for r in boundary)
assert degrees == {2:49, 3:14}
selected, binary = echelon(boundary, 2)
assert len(binary) == len(facets)
minor = determinant([boundary[i] for i in selected])
_, ternary = echelon(boundary, 3)
assert len(ternary) == 27
z = [int(j not in ternary) for j in range(len(facets))]
for j in sorted(ternary, reverse=True):
    z[j] = -sum(a*b for a,b in zip(ternary[j][j+1:], z[j+1:])) % 3
assert all(z) and all(sum(a*b for a,b in zip(r,z)) % 3 == 0 for r in boundary)
assert abs(minor) == 3
print("five-set facets", len(facets), "ridge degrees", sorted(degrees.items()))
print("binary rank", len(binary), "ternary rank", len(ternary), "integer minor", minor)
print("ternary cycle in lexicographic facet order", z)

# Determine the whole physical closure on this ground. A five-set in the
# rational span must use only occupied four-ridges. In each such column
# outside the family, one original facet can be exchanged to get a unit.
candidates = [t for t in combinations(range(8), 5) if t not in facets
              and all(r in ridges for r in combinations(t, 4))]
assert len(candidates) == 7
for coface in candidates:
    y = [(-1)**coface.index(next(iter(set(coface)-set(r)))) if set(r)<=set(coface) else 0
         for r in ridges]
    adjugate_coordinates = []
    for j in range(len(facets)):
        square = [boundary[i][:] for i in selected]
        for h, i in enumerate(selected):
            square[h][j] = y[i]
        adjugate_coordinates.append(determinant(square))
    assert all(sum(a*b for a, b in zip(row, adjugate_coordinates)) == minor*target
               for row, target in zip(boundary, y))
    assert {abs(a) for a in adjugate_coordinates} == {1, 2}
print("extra physical columns supported on the same rows", len(candidates))
print("each extra column admits a literal determinant-one exchange")
