"""Exact finite checks for the all-group hole-growth argument."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
import json
from sympy import Matrix


@lru_cache(None)
def mobius_phi(n):
    remaining, mu, phi, p = n, 1, n, 2
    while p*p <= remaining:
        if remaining % p == 0:
            phi -= phi//p
            remaining //= p
            mu = -mu
            if remaining % p == 0:
                mu = 0
            while remaining % p == 0:
                remaining //= p
        p += 1
    if remaining > 1:
        mu = -mu
        phi -= phi//remaining
    return mu, phi


def rat_root(c, d, axes):
    value = sum((Fraction(x*y, k) for x, y, k in zip(c,d,axes)), Fraction())
    mu, phi = mobius_phi(value.denominator)
    return Fraction(mu, phi)


def sub(x,y,axes):
    return tuple((a-b)%q for a,b,q in zip(x,y,axes))


def add(x,y,axes):
    return tuple((a+b)%q for a,b,q in zip(x,y,axes))


def ord_of(x,axes):
    return lcm(*(q//gcd(q,a) for q,a in zip(axes,x)))


def group(axes):
    return list(product(*(range(q) for q in axes)))


def expected_neg(L):
    return Fraction(sum(mobius_phi(k)[0] < 0 for k in range(1,L+1) if L%k == 0),L)


out = Counter()
for L in range(2,401):
    exact = sum((max(-Fraction(*mobius_phi(L//gcd(k,L))),0) for k in range(L)),Fraction()) / L
    assert exact == expected_neg(L)
    out["exact_cyclic_negative_part_expectations"] += 1

for axes in [(4,), (6,), (8,), (9,), (10,), (12,), (2,2), (2,3), (2,4), (3,3), (2,2,2)]:
    G = group(axes)
    n = len(G)
    zero = G[0]
    for r in range(1,min(4,n)+1):
        for support in combinations(G,r):
            for weights in [tuple([1]*r),tuple(range(1,r+1))]:
                diag = sum(w*w for w in weights)
                pairs = [(sub(x,y,axes),a*b) for x,a in zip(support,weights)
                         for y,b in zip(support,weights) if x!=y]
                z = 0
                for c in G:
                    scores = [(rat_root(c,d,axes),w) for d,w in pairs]
                    norm = diag + sum(s*w for s,w in scores)
                    assert norm >= 0
                    neg = sum(max(-s,0)*w for s,w in scores)
                    assert norm != 0 or neg >= diag
                    z += norm == 0
                exact_bound = sum((w*expected_neg(ord_of(d,axes)) for d,w in pairs),Fraction()) / diag
                rough_bound = (r-1)*max((expected_neg(ord_of(d,axes)) for d,_ in pairs),default=0)
                assert Fraction(z,n) <= exact_bound <= rough_bound
                out["weighted_masks_verified"] += 1
                out["individual_character_zero_tests"] += n

for axes in [(4,), (8,), (12,), (2,3), (2,6), (3,3), (2,2,2)]:
    G = group(axes)
    zero = G[0]
    n = len(G)
    subgroups = set()
    for generator in G:
        K = frozenset(tuple(k*x%q for x,q in zip(generator,axes))
                      for k in range(ord_of(generator,axes)))
        subgroups.add(K)
    for size in range(1,5):
        for A in combinations(G,size):
            sums = [add(add(a,b,axes),c,axes) for a,b,c in combinations_with_replacement(A,3)]
            if len(set(sums)) != len(sums):
                continue
            out["B3_sets"] += 1
            diffs = Counter(sub(a,b,axes) for a in A for b in A)
            g = Counter(sub(add(a,b,axes),c,axes) for a in A for b in A for c in A)
            J = {sub(add(a,a,axes),b,axes) for a in A for b in A}
            assert len(J) == size**2
            assert all(g[x] == 2*(x in g)-(x in J)+(2*size-2)*(x in A) for x in G)
            assert 2*len(g) == size**3-size**2+2*size
            assert all(diffs[x] <= 1 for x in G if x!=zero)
            for K in subgroups:
                ann = [c for c in G if all(rat_root(c,d,axes)==1 for d in K)]
                eq = sum((sum(v*rat_root(c,d,axes) for d,v in diffs.items()) for c in ann),Fraction()) / len(ann)
                assert eq == size + sum(diffs[d] for d in K if d!=zero)
                assert size <= eq <= size+len(K)-1
                exceptional = sum(all(2*x%q==0 for x,q in zip(c,axes)) for c in ann)
                assert Fraction(exceptional,len(ann)) <= Fraction(len(K),size)
                out["quotient_first_moments_and_parity_bounds"] += 1
    # An integer convolution ledger with both nontrivial and singular examples.
    for A in [G[:1], G[:3], G[::2], G, list(reversed(G[:3]))+G[:2]]:
        weights = Counter(A)
        M = Matrix([[weights[sub(x,y,axes)] for y in G] for x in G])
        coeff = M.charpoly().all_coeffs()
        value = next(c for c in reversed(coeff) if c!=0)
        z = sum(sum((weights[x]*weights[y]*rat_root(c,sub(x,y,axes),axes)
                    for x in weights for y in weights),Fraction())==0 for c in G)
        assert coeff[-z-1] == value and all(a == 0 for a in coeff[len(coeff)-z:])
        assert value.is_Integer and abs(value)>=1
        out["integer_pseudodeterminants"] += 1
print(json.dumps(dict(sorted(out.items())),sort_keys=True))
