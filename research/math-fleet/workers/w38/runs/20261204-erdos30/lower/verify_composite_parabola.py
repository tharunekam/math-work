#!/usr/bin/env python3
"""Finite checks of composite parabola classifications, including doubled marks."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json


def graph_sidon(n, marks):
    sums = [((x+y) % n, (x*x+y*y) % n)
            for x, y in combinations_with_replacement(marks, 2)]
    return len(sums) == len(set(sums))


def cyclic_sidon(n, marks):
    sums = [(x+y) % n for x, y in combinations_with_replacement(marks, 2)]
    return len(sums) == len(set(sums))


def graph_obstructions(n):
    supports = defaultdict(list)
    for x, y in combinations_with_replacement(range(n), 2):
        supports[((x+y) % n, (x*x+y*y) % n)].append((x,y))
    return {frozenset(a+b) for pairs in supports.values() for a,b in combinations(pairs, 2)}


def crt(x, y, p, q):
    return x + p*(((y-x)*pow(p,-1,q)) % q)


def semiprime(p, q):
    n = p*q
    rectangles = {frozenset(crt(x,y,p,q) for x,y in product(xs, ys))
                  for xs in combinations(range(p),2) for ys in combinations(range(q),2)}
    actual = graph_obstructions(n)
    assert actual == rectangles
    report = dict(p=p, q=q, collision_supports=len(actual))
    if q >= comb(p,2):
        pairs = list(combinations(range(p),2))
        a = [crt(x,j,p,q) for j in range(q) for x in (pairs[j] if j<len(pairs) else (0,))]
        assert len(a) == q+comb(p,2) and graph_sidon(n,a)
        report["attained_exact_maximum"] = len(a)
    return report


def square(p):
    best = max((tuple(a) for k in range(1,p+1) for a in combinations(range(p),k)
                if cyclic_sidon(p,a)), key=len)
    marks = [t + p*x for t in range(p) for x in best]
    assert graph_sidon(p*p, marks)
    local = graph_obstructions(p*p)
    assert all(len({x % p for x in s}) == 1 for s in local)
    return dict(p=p, cyclic_fibre_max=len(best), attained_exact_maximum=len(marks))


def cube(p):
    n = p**3
    marks = []
    for outer in range(p):
        for j in range(p):
            x = outer + p*j
            marks.append(x)
            if j < (p-1)//2:
                marks.append(x + (j+1)*p*p)
    assert len(set(marks)) == p*(3*p-1)//2 and graph_sidon(n, marks)
    return dict(p=p, attained_exact_maximum=len(marks))


def even(p):
    for choices in product([0,1],repeat=p):
        assert graph_sidon(2*p, [x+p*c for x,c in enumerate(choices)])
    assert all(not graph_sidon(2*p,(i,i+p)) for i in range(p))
    return dict(p=p, transversals=2**p, attained_exact_maximum=p)


def digit_sidon(n, a, coeff=1):
    b = [x+n*((x*x+coeff*x) % n) for x in a]
    sums = [x+y for x,y in combinations_with_replacement(b, 2)]
    return len(sums) == len(set(sums))


def digit_subsets():
    report = []
    for n in [4,6,8,9,10,12,14,15]:
        p = next(v for v in range(2,n) if n%v==0)
        d = n//p
        count = best = 0
        for k in range(n+1):
            for a in combinations(range(n),k):
                if not digit_sidon(n,a):
                    continue
                rows = [sum(x%d==c for x in a) for c in range(d)]
                assert sum(t*(t-1) for t in rows) <= (2*p-2)*(2*p-1)
                assert k <= d+(p-1)*(2*p-1)
                assert k*k <= d*(k+(2*p-2)*(2*p-1))
                count += 1
                best = max(k,best)
        report.append(dict(n=n, sidon_subsets=count, exact_max=best))
    return report


def field_mul(x,y,q,poly):
    a = 0
    while y:
        if y&1:
            a ^= x
        y >>= 1
        x <<= 1
        if x&q:
            x ^= poly
    return a


def balanced(p,q,ell,poly):
    assert ell*ell <= min(p,q)
    support = []
    for x,y in product(range(ell), repeat=2):
        for slope in range(ell):
            intercept = y ^ field_mul(slope, x, ell, poly)
            support.append(crt(x+ell*y,slope+ell*intercept,p,q))
    n = p*q
    assert len(set(support)) == ell**3 and graph_sidon(n, support)
    lower = [x for x in support if 2*x<n]
    upper = [x for x in support if 2*x>=n]
    kept = max([lower,upper],key=len)
    assert 2*len(kept)>=ell**3 and digit_sidon(n,kept,coeff=0)
    return dict(p=p,q=q,ell=ell,crt_marks=len(support),integer_marks=len(kept))


def main():
    semi = [semiprime(p,q) for p,q in [(3,5),(3,7),(3,11),(5,7),(5,11),(5,13),(7,23)]]
    squares = [square(p) for p in (3,5,7,11)]
    cubes = [cube(p) for p in (3,5,7)]
    evens = [even(p) for p in (3,5,7,11)]
    small_digits = digit_subsets()
    balanced_digits = [balanced(7,11,2,3),balanced(17,19,4,7),balanced(67,71,8,11)]
    skew_digits = []
    for p,q in [(2,5),(2,17),(2,61),(3,11),(5,13),(7,23)]:
        assert digit_sidon(p*q, range(q), coeff=0)
        skew_digits.append(dict(p=p,q=q,integer_marks=q))
    print(json.dumps(dict(status="PASS", arithmetic="exact modular arithmetic",
                          scope="All collision supports for the seven semiprimes; all cyclic "
                                "fibre subsets for the four squares; exact cube witnesses; "
                                "all transversals for the four twice-prime tests.",
                          semiprimes=semi, squares=squares, cubes=cubes, twice_prime=evens,
                          all_small_digit_subsets=small_digits, balanced_integer_witnesses=balanced_digits,
                          skew_integer_witnesses=skew_digits),indent=2))


if __name__ == "__main__":
    main()
