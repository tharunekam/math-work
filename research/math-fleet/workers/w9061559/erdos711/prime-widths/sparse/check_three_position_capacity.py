"""Finite audit of the written three-position inequalities; not a kernel proof."""
from itertools import combinations, product
import json
import random


def missing(x, y, z):
    return sum(max(0, x + z - 1 - 2*i - y) for i in range(min(x, z)))


def check_sets(A, B, C, u, v, w):
    x, y, z = map(len, (A, B, C))
    target = {w*b for b in B}
    actual = sum(u*a + v*c in target for a in A for c in C)
    assert actual <= x*z - missing(x, y, z)


# All nonempty subsets of five sites, and all triples of those subsets.
sets = [c for k in range(1, 6) for c in combinations(range(-2, 3), k)]
small = 0
for A, B, C in product(sets, repeat=3):
    for u, v, w in [(1, 1, 2), (1, 2, 3), (2, 3, 5)]:
        check_sets(A, B, C, u, v, w)
        small += 1

# Size-only audit using the chain sum, not the closed formula in the proof.
size_count = 0
for x, y, z in product(range(1, 81), repeat=3):
    lost = missing(x, y, z)
    if abs(x-z) <= y <= x+z:
        assert lost == (x+z-y)**2//4
    max_layer_m = min(x*y, y*z, x*z-lost)
    assert (x+y+z)**2 >= 12*max_layer_m-3
    max_block_t = min(x*y, y*z, x*z, (x*y+y*z+x*z-lost)//3)
    if max_block_t >= 10:
        assert (100*(x+y+z))**2 > 309**2*max_block_t
    size_count += 1

# Equality/negative controls for the coefficient and additive correction.
# Two layers with two sites and middle layer of size one permit exactly two
# arithmetic triples: (-1,0,1) and (1,0,-1). S^2=25, vs 12m=24.
# A genuinely sharp instance of the -3 term: all three singleton layers.
assert 3**2 == 12*1-3
# Equal 3-site endpoint sets and a 3-site target: four of nine grid pairs
# can be removed by a poorly chosen target, but the central target of size
# three has seven. Therefore pretending the deficit is always >=3 is false.
A=C=range(3); target={1,2,3}
actual=sum(a+c in target for a in A for c in C)
assert actual == 7 and missing(3,3,3) == 2

rng = random.Random(71120261207)
random_count = 0
for _ in range(10000):
    A, B, C = [rng.sample(range(-100,101), rng.randrange(1,30)) for _ in range(3)]
    u,v = rng.randrange(1,12), rng.randrange(1,12)
    check_sets(A,B,C,u,v,u+v)
    random_count += 1

# Test the layered theorem on generated integer AP families including negative starts.
family_count = triples_count = 0
for _ in range(2000):
    m = rng.randrange(1, 100)
    k = rng.randrange(3, 10)
    directions = rng.sample(range(1, 200), m)
    starts = [rng.randrange(-100,101) for _ in directions]
    layers = [{a+j*d for a,d in zip(starts,directions)} for j in range(k)]
    sizes = list(map(len,layers))
    for i,j,l in combinations(range(k),3):
        assert (sizes[i]+sizes[j]+sizes[l])**2 >= 12*m-3
        triples_count += 1
    assert (3*sum(sizes))**2 >= k*k*(12*m-3)
    family_count += 1

print(json.dumps(dict(exhaustive_set_triples=small, size_triples=size_count,
                      random_weighted_set_triples=random_count,
                      progression_families=family_count,
                      progression_layer_triples=triples_count,
                      controls=2, failures=0),indent=2))
