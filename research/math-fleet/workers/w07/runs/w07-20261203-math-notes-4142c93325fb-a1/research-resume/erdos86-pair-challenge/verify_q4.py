"""Exhaustively verify the Q4 result independently, counting empty and opposite-edge faces directly."""
from collections import Counter
from itertools import combinations, product
import numpy as np

vertices = range(16)
edges = [(v, d) for d in range(4) for v in vertices if not v & (1 << d)]
index = {edge: k for k, edge in enumerate(edges)}
faces = []
for d, f in combinations(range(4), 2):
    for v in vertices:
        if not v & ((1 << d) | (1 << f)):
            parallel_a = (1 << index[v, d]) | (1 << index[v ^ (1 << f), d])
            parallel_b = (1 << index[v, f]) | (1 << index[v ^ (1 << d), f])
            faces.append((parallel_a, parallel_b))


def projections(offset):
    internal = [a | b for a, b in faces if (a | b) & ~(65535 << offset) == 0]
    return [mask << offset for mask in range(65536)
            if all((mask << offset) & square != square for square in internal)]


def edge_permutations():
    for translate, flip_first, flip_last in product(vertices, range(2),range(2)):
        permutation = (flip_first, 1 - flip_first, 2 + flip_last, 3 - flip_last)
        remap = []
        for v, d in edges[:16]:
            w = translate
            for old, new in enumerate(permutation):
                if v & (1 << old):
                    w ^= 1 << new
            remap.append(1 << index[w & ~(1 << permutation[d]), permutation[d]])
        yield remap


fixed = projections(0)
free = np.array(projections(16), dtype=np.uint32)
assert len(fixed) == len(free) == 15 ** 4
sizes = np.array([int(b).bit_count() for b in free], dtype=np.int8)
transforms = list(edge_permutations())
unseen = set(fixed)
hist = Counter()
orbits = 0
for a in fixed:
    if a not in unseen:
        continue
    bits = [k for k in range(16) if a & (1 << k)]
    orbit = {sum(remap[k] for k in bits) for remap in transforms}
    assert orbit <= unseen
    unseen.difference_update(orbit)
    orbits += 1
    # A mixed square forbids a completion precisely if it contains both missing edges.
    okay = np.ones(len(free), dtype=bool)
    for p, q in faces:
        b = (p | q) & 65535
        c = (p | q) ^ b
        if b and c and a & b == b:
            okay &= (free & c) != c
    max_edges = sizes[okay].max()
    candidates = a | free[okay & (sizes == max_edges)]
    defects = np.zeros(len(candidates), dtype=np.int16)
    for p, q in faces:
        observed = candidates & (p | q)
        defects += observed == 0
        defects -= (observed == p) | (observed == q)
    best_defect = int(defects.min())
    hist[best_defect] += len(orbit)

assert not unseen
print('fixed configurations',len(fixed),'orbits',orbits,'worst best-completion defect',max(hist))
print('D : fixed configurations',sorted(hist.items()))
assert hist == {-8:82, -7:1328, -6:7036, -5:14032, -4:13223,
                -3:8720, -2:4344, -1:1312, 0:548}
