"""Reconstruct the exact cone pair and its two cut projections from actual subsets."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json


def subsets(faces, size):
    return sorted({tuple(s) for face in faces for s in combinations(face, size)})


def boundary(rows, columns):
    return [[sum((-1)**k for k in range(len(col)) if col[:k]+col[k+1:] == row)
             for col in columns] for row in rows]


def rank_det(matrix, p=0):
    nrows = len(matrix)
    ncols = len(matrix[0]) if nrows else 0
    a = [[x % p if p else Fraction(x) for x in row] for row in matrix]
    rank = 0
    determinant = 1
    for j in range(ncols):
        pivot = next((i for i in range(rank, nrows) if a[i][j]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[rank], a[pivot] = a[pivot], a[rank]
            determinant *= -1
        value = a[rank][j]
        determinant *= value
        inv = pow(int(value), -1, p) if p else 1/value
        for i in range(rank+1, nrows):
            coeff = a[i][j]*inv
            if coeff:
                a[i] = [(x-coeff*y) % p if p else x-coeff*y
                        for x, y in zip(a[i], a[rank])]
        rank += 1
    return rank, int(determinant) if rank == nrows == ncols else None


def vertices(mask):
    return tuple(i for i in range(mask.bit_length()) if mask & (1 << i))


base = Path(__file__).resolve().parents[1]
witness = json.loads((base/'order-eight-receipt.json').read_text())['witnesses']['3']
blue = [vertices(m) + (7,) for m in witness[0]]
upper = [vertices(m) + (7,) for m in witness[1]]
tetra = subsets(upper, 4)
tri = subsets(upper, 3)
qb = boundary(blue, upper)
q = boundary(tetra, upper)
r, det = rank_det(qb)
assert (r, abs(det)) == (8, 3)
inds = [[i for i in range(8) if qb[i][j]] for j in range(8)]
edges = [tuple(b) for b in inds if len(b) == 2]
triple, = [tuple(b) for b in inds if len(b) == 3]
neighbors = {i: [] for i in range(8)}
for i, j in edges:
    neighbors[i].append(j)
    neighbors[j].append(i)
center, = [i for i, ns in neighbors.items() if len(ns) == 3]
leaves = {i for i, ns in neighbors.items() if len(ns) == 1}
assert leaves == set(triple)
lengths = []
for leaf in triple:
    cur, prev, n = leaf, None, 0
    while cur != center:
        nxt, = [i for i in neighbors[cur] if i != prev]
        prev, cur, n = cur, nxt, n + 1
    lengths.append(n)
assert sorted(lengths) == [1, 3, 3]
# One omitted row and the seven graph columns form a unit tree minor.
edgecols = [j for j, term in enumerate(inds) if len(term) == 2]
for i in range(8):
    tree = [[qb[u][j] for j in edgecols] for u in range(8) if u != i]
    assert abs(rank_det(tree)[1]) == 1
E = boundary(tri, tetra)
red = [t for t in tetra if t not in blue]
bluepos = [tetra.index(t) for t in blue]
C = [[sum(E[i][s]*q[s][j] for s in bluepos) for j in range(8)] for i in range(len(tri))]
interface_ranks = {str(p): rank_det(C,p)[0] for p in [0,2,3]}
red_boundary = boundary(tri, red)
blue_boundary = boundary(tri, blue)
side_ranks = {name: {str(p): rank_det(a,p)[0] for p in [0,2,3]}
              for name, a in [('all', E), ('red', red_boundary), ('blue', blue_boundary)]}
assert rank_det(q)[0] == len(upper)
assert side_ranks['red']['0'] == side_ranks['red']['3']+1
for row in C:
    assert all(abs(e)<=1 for e in row)
print(json.dumps({'apex':7, 'blue_tetrahedra':blue, 'upper_simplices':upper,
                  'minority_tree_edges':edges,'opposite_minority_simplex_blue_majority':triple,
                  'minority_tree_arm_lengths':sorted(lengths), 'blue_projection_determinant':det,
                  'tree_cofactor_abs_list':[1]*8, 'simplex_counts':[len(subsets(upper,i)) for i in range(1,6)],
                  'interface_ranks':interface_ranks,'tetrahedron_boundary_ranks':side_ranks}, indent=2))
