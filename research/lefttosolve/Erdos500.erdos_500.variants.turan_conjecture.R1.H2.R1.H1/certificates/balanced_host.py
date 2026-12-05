"""Check the six-slot score exactly on balanced cyclic Turán examples of several sizes."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import comb, perm

from coefficients import F, G, M1, M2, ROOT_PAIRS, ROOT_TRIPLES, f, form, g, g0


def partitions(slots):
    """A restricted-growth string records which sampled vertices coincide."""
    if slots == 0:
        yield ()
        return
    for prefix in partitions(slots - 1):
        for vertex in range(max(prefix, default=-1) + 2):
            yield (*prefix, vertex)


def complement_edge(vertices, colors):
    if len(set(vertices)) < 3:
        return 0
    c = [colors[v] for v in vertices]
    if len(set(c)) == 1:
        return 1
    if len(set(c)) == 3:
        return 0
    repeated = next(x for x in c if c.count(x) == 2)
    return int((repeated + 1) % 3 not in c)


def sample_score(shape, colors):
    def edge(i, j, k):
        return complement_edge((shape[i], shape[j], shape[k]), colors)
    root = sum(edge(*v) << i for i,v in enumerate(ROOT_TRIPLES))
    x, y = (sum(edge(*p,v) << i for i,p in enumerate(ROOT_PAIRS)) for v in (4,5))
    correction = 0
    if root == 1:
        left, right = [f(F[v]) if v in F else (0,)*4 for v in (x,y)]
        correction = 3*form(M1,left,right)
    if root == 3:
        left, right = [g(G[v]) if v in G else (0,)*5 for v in (x,y)]
        a, b = [g0(G[v]) if v in G else 0 for v in (x,y)]
        correction = 3*form(M2,left,right) + 36*a*b
    lhs = 8*(9*edge(0,1,2)-4)*(1-edge(0,3,4))
    return lhs, correction


def summarized_samples():
    counts = Counter()
    for shape in partitions(6):
        distinct = max(shape)+1
        for colors in product(range(3),repeat=distinct):
            multiplicities = tuple(sorted(colors.count(c) for c in range(3)))
            counts[multiplicities, *sample_score(shape,colors)] += 1
    return counts


def check(t, counts):
    n = 3*t
    edges = 2*t**3 - 3*t**2 + t
    p = Fraction(6*edges,n**3)
    assert p == Fraction(4,9)-Fraction(2,n)+Fraction(2,n**2)
    assert comb(n,3)-edges == t**3+3*comb(t,2)*t
    tuples = injections = lhs = correction = injective_score = 0
    for (sizes, first, second), choices in counts.items():
        if max(sizes) > t:
            continue
        mass = choices * perm(t,sizes[0]) * perm(t,sizes[1]) * perm(t,sizes[2])
        tuples += mass
        lhs += mass*first
        correction += mass*second
        if sum(sizes) == 6:
            injections += mass
            injective_score += mass*(first-second)
    assert tuples == n**6 and injections == perm(n,6)
    assert Fraction(lhs,tuples) == 72*(p-Fraction(4,9))*(1-p)
    assert correction >= 0 and injective_score == 0
    return dict(n=n, edges=edges, ordered_edge_probability=str(p),
                tuples=tuples, injective_tuples=injections,
                correction_mean=str(Fraction(correction,tuples)),
                score_mean=str(Fraction(lhs-correction,tuples)),
                injective_score_sum=injective_score)


if __name__ == "__main__":
    # Four distinct vertices may have repeated colors.
    profiles = {sum(complement_edge(tuple(j for j in range(4) if j != i),cs)
                    for i in range(4)) for cs in product(range(3),repeat=4)}
    assert profiles == {1,2,4}
    counts = summarized_samples()
    print(json.dumps(dict(four_set_edge_counts=sorted(profiles),
                          hosts=[check(t,counts) for t in (2,3,10,100,1000)]),indent=2))
