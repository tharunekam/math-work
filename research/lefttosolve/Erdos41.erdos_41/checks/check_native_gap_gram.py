"""Exact Gaussian-integer checks of native lag compression at several orders."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial
from random import Random
import json


def multisums(sites, order):
    return {p: sum(p) for p in combinations_with_replacement(sites, order)}


def weight(rng):
    return complex(rng.randrange(-3, 4), rng.randrange(-3, 4))


def mass(z):
    # All values are Gaussian integers below the IEEE exact integer bound.
    return int(z.real)**2 + int(z.imag)**2


def gram_checks(sites, h, rng):
    k = h-1
    faces = multisums(sites, k)
    top = multisums(sites, h)
    assert len(top) == len(set(top.values()))
    residual = list(multisums(sites, k-1))
    tests = 0
    for _ in range(4):
        ps = {p: weight(rng) for p in faces}
        qs = {p: weight(rng) for p in faces}
        left = {faces[p]: w for p, w in ps.items()}
        right = {faces[p]: z for p, z in qs.items()}
        intensity = defaultdict(complex)
        for u, w in left.items():
            for v, z in right.items():
                intensity[u-v] += w*z.conjugate()
        diagonal = sum(ps[p]*qs[p].conjugate() for p in faces)
        for b in sites:
            for a in sites:
                expected = diagonal if b == a else sum(
                    ps[tuple(sorted((b,)+r))]*qs[tuple(sorted((a,)+r))].conjugate()
                    for r in residual)
                assert intensity[b-a] == expected
                tests += 1
        H = sum(map(mass, ps.values()))
        face_trace = sum(len(set(p))*mass(w) for p, w in ps.items())
        assert face_trace <= k*H
        for _ in range(10):
            f = {a: weight(rng) for a in sites}
            product = defaultdict(complex)
            for a in sites:
                for p in faces:
                    product[a+faces[p]] += f[a]*ps[p]
            norm = sum(map(mass, product.values()))
            base = H*sum(map(mass, f.values()))
            assert base <= factorial(h)*norm and norm <= h*base
    return dict(order=h, sites=sites, matrixEntries=tests, productNormTests=40)


def two_tone_test(sites):
    pairs = multisums(sites, 2)
    if len(pairs) != len(set(pairs.values())):
        return None
    gaps = {b-a: (a,b) for a,b in combinations(sites, 2)}
    mismatch = False
    probes = 0
    for u, v in combinations(pairs, 2):
        if pairs[u] < pairs[v]:
            low, high = u,v
        else:
            low, high = v,u
        d = pairs[high]-pairs[low]
        if d not in gaps:
            continue
        a,b = gaps[d]
        probes += 1
        if not any(tuple(sorted((a,t))) == low and tuple(sorted((b,t))) == high for t in sites):
            mismatch = True
    triples = multisums(sites, 3)
    b3 = len(triples) == len(set(triples.values()))
    assert b3 == (not mismatch)
    return b3, probes


if __name__ == '__main__':
    rng = Random(341021)
    rows = [(2, [0,1,4,13,32,71,124,218]), (3,[0,1,4,13,32,71,124,218]),
            (4,[0,1,5,25,125,625]), (5,[0,1,6,36,216,1296])]
    rows_checked = [gram_checks(s, h, rng) for h,s in rows]
    true = false = probes = 0
    for n in range(2, 7):
        for rest in combinations(range(1, 23), n-1):
            outcome = two_tone_test((0,)+rest)
            if outcome is None:
                continue
            valid, extra = outcome
            true += int(valid)
            false += int(not valid)
            probes += extra
    witnesses = []
    for k in range(1,5):
        n = 80
        H = comb(n,k)
        off = comb(n-2,k-1)
        defect = Fraction(2*(n-1)*off,H)
        assert defect == Fraction(2*k*(n-k),n)
        witnesses.append(dict(order=k+1, sites=n, normalizedTraceNorm=str(defect)))
    print(json.dumps(dict(weighted=rows_checked, twoTone=dict(B3=true, SidonNonB3=false,
          nativeFrequencyPairs=probes), flat=witnesses), indent=2))
