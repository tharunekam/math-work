"""Certify one 18-site abstract color template and its exact four-site tests."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import json
import numpy as np

GROUPS = ((0, 6, 11), (1, 9, 18), (8, 12, 15), (2, 7), (4, 13),
          (16, 17), (10, 14), (3, 5))
V = range(18)
EDGES = list(combinations(range(4), 2))
PERMS = list(permutations(range(4)))
REORDERS = [[EDGES.index(tuple(sorted((p[i], p[j])))) for i, j in EDGES]
            for p in PERMS]
color_of = {u: i for i, group in enumerate(GROUPS) for u in group}
def color(a, b):
    assert a != b
    return color_of[(a + b) % 19]

def pattern(word):
    seen = {}
    return tuple(seen.setdefault(e, len(seen)) for e in word)

def shape(word):
    return min(pattern(word[j] for j in perm) for perm in REORDERS)

def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])
def mul(a, b):
    return (a[0]*b[0] + 7*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def witness_key(points, cross_term):
    """Each coordinate is an integer pair representing a+b sqrt(7).
    The positive definite norm is x*x+cross_term*x*y+y*y."""
    def vector(i, j):
        return tuple(sub(y, x) for x, y in zip(points[i], points[j]))
    for i, j, k in combinations(range(4), 3):
        x, y = vector(i, j)
        a, b = vector(i, k)
        if mul(x, b) == mul(y, a):
            return None
    values = []
    for i, j in EDGES:
        x, y = vector(i, j)
        r = add(mul(x, x), mul(y, y))
        values.append(add(r, mul(x, y)) if cross_term else r)
    return shape(values)

def witnesses():
    table = {}
    points = list(product(range(5), repeat=2))
    for h in (0, 1):
        for triple in combinations(points[1:], 3):
            pts = [((x, 0), (y, 0)) for x, y in [(0, 0), *triple]]
            key = witness_key(pts, h)
            if key is not None:
                table.setdefault(key, (h, pts))
    # Multiplying all example coordinates by 4 or 5 removes denominators.
    for C, D, B in [
        (((3,0), (4,0)), ((3,0), (-4,0)), ((5,0), (0,0))),
        (((3,0), (0,1)), ((2,0), (2,0)), ((4,0), (0,0))),
        (((1,1), (-1,1)), ((2,0), (2,0)), ((4,0), (0,0)))
    ]:
        pts = [((0,0), (0,0)), B, C, D]
        key = witness_key(pts, 0)
        assert key is not None
        table.setdefault(key, (0, pts))
    return table

def hereditary():
    masks = [0] * (1 << len(V))
    counts = [8] * (len(V)+1)
    cover = [len(V)] * 9
    independent = [0] * 256
    for s in range(1, len(masks)):
        last = s & -s
        vertex = last.bit_length()-1
        rest = s ^ last
        word = masks[rest]
        while rest:
            bit = rest & -rest
            word |= 1 << color(vertex, bit.bit_length()-1)
            rest ^= bit
        masks[s] = word
        k = s.bit_count()
        counts[k] = min(counts[k], word.bit_count())
        independent[word] = max(independent[word], k)
        if k<18:
            assert word.bit_count() >= k//2
    for fam in range(1, 256):
        alpha = max(size for palette, size in enumerate(independent) if not (palette & fam))
        q = fam.bit_count()
        cover[q] = min(cover[q], 18-alpha)
        assert 18-alpha >= 2*q+1
    return counts[1:], cover[1:]

MONOMIALS = list(combinations_with_replacement(range(8), 3))
COLUMN = {term: i for i, term in enumerate(MONOMIALS)}
def gram_row(s):
    anchor, *others = s
    # This is twice the ordinary three-by-three Gram matrix of vectors
    # measured from the anchor, using one global variable per squared length.
    entries = {}
    for i, u in enumerate(others):
        for j, v in enumerate(others):
            terms = [(color(anchor, u), 1), (color(anchor, v), 1)]
            if u != v:
                terms.append((color(u, v), -1))
            entries[i,j] = terms
    row = np.zeros(len(MONOMIALS), dtype=np.int64)
    for p in permutations(range(3)):
        inversions = sum(p[i] > p[j] for i,j in combinations(range(3),2))
        sign = (-1)**inversions
        for (a,x),(b,y),(c,z) in product(*(entries[i,p[i]] for i in range(3))):
            row[COLUMN[tuple(sorted((a,b,c)))]] += sign*x*y*z
    return row

def gram_rank(quads):
    prime = 1009
    basis = {}
    selected = []
    for q in quads:
        row = gram_row(q) % prime
        for j in range(len(row)):
            if not row[j]:
                continue
            if j in basis:
                row = (row-row[j]*basis[j]) % prime
            else:
                basis[j] = (pow(int(row[j]), -1, prime) * row) % prime
                selected.append(q)
                break
        if len(basis) == len(MONOMIALS):
            break
    return {"prime":prime, "columns":len(MONOMIALS), "rank":len(basis), "independent_quartets":selected}

if __name__ == "__main__":
    assert len(color_of)==19
    quads=list(combinations(V,4))
    tab=witnesses()
    hist=Counter(shape([color(s[i], s[j]) for i,j in EDGES]) for s in quads)
    assert set(hist) <= tab.keys()
    apex=Counter(sum(color(a,c)==color(b,c) for c in V if c not in (a,b))
                 for a,b in combinations(V,2))
    assert max(apex)<=2
    mins, covers=hereditary()
    post_deletion_min_degrees = []
    for a, b in combinations(range(8), 2):
        degrees = [sum(color(i,j) not in (a,b) for j in V if i != j) for i in V]
        post_deletion_min_degrees.append(min(degrees))
    assert min(post_deletion_min_degrees) >= 9
    rank=gram_rank(quads)
    assert rank["rank"] == rank["columns"] == 120
    print(json.dumps({"groups":GROUPS,"minimum_palette_by_cardinality":mins,
        "minimum_vertex_cover_by_color_count":covers,"apex_histogram":apex,
        "four_subsets":len(quads),"pair_deletions_minimum_degree":min(post_deletion_min_degrees),"individual_shape_witnesses":[
        {"equality_word":k,"occurrences":hist[k],"cross_term":tab[k][0],"coordinates":tab[k][1]}
        for k in sorted(hist)],"simultaneous_gram_certificate":rank},sort_keys=True,indent=2))
