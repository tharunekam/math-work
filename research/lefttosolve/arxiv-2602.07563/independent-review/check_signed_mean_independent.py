"""Exact checks via infinity jets of the holding queue and actual edge-set unions."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial
from pathlib import Path
import json


def infinity_jet(m, n, k):
    dimension = k+2
    unit = (F(1),)+(F(0),)*(dimension-1)

    @cache
    def state(i, q):
        if i > k:
            return unit
        if q == 0:
            return state(i+1, 1)
        clocks = m-i+q
        a = F(m*n*q, k*(n-k+i)*clocks)
        p = F(m-i, clocks)
        exit_jet = state(i+1, q+1) if p else unit
        death_jet = state(i, q-1)
        out = [F(0)]
        for d in range(1, dimension):
            pred = p*exit_jet[d-1] + (1-p)*death_jet[d-1]
            out.append((pred-out[-1])/a)
        return tuple(out)

    return state(1, 1)


def matching_count(m, n, k):
    return comb(m,k)*comb(n,k)*factorial(k)


def check_unions(m, n, k):
    matchings = [frozenset(zip(rows, cols)) for rows in combinations(range(m), k)
                 for cols in permutations(range(n), k)]
    mult = Counter(a|b for a,b in combinations(matchings, 2) if len(a|b)==k+1)
    observed = Counter(mult.values())
    b, c = m-k+1, n-k+1
    conflicts = matching_count(m,n,k-1)*(b*comb(c,2)+c*comb(b,2))
    disjoint = matching_count(m,n,k+1)
    assert observed[1] == conflicts
    assert observed[comb(k+1,2)] == disjoint
    assert sum(observed.values()) == conflicts+disjoint


def main():
    cases = 0
    for k in range(2, 13):
        H = sum(F(1,j) for j in range(1,k+1))
        N = k*(k-1)//2
        for m in {k,k+1,2*k+1,k*k+5}:
            for n in {k,k+2,3*k+1,k*k+9}:
                coeff = infinity_jet(m,n,k)
                R = F(m*n,k)
                assert not any(coeff[:k])
                assert coeff[k] == matching_count(m,n,k)/R**k
                correction = (k*(1+m+n-2*k)+(m-k)*(n-k)*H)/R
                assert coeff[k+1] == -correction*coeff[k]
                pivot = sum(F(k*(m-j)*(n-k+i),m*n*(i-j)) for i in range(1,k+1)
                            for j in range(i))
                p, q = F(k,m), F(k,n)
                sym = F(2*k,k-1)*(H-1)+(p+q)*(F(3,2)-H)
                sym += p*q*(F(k*k-6*k-1,3*k*(k-1))*H
                            - F(11*k*k-78*k+31,18*k*(k-1)))
                assert sym == (pivot-correction)/N
                cases += 1
    unions = 0
    for k in (2,3):
        for m in range(k,k+2):
            for n in range(k,k+2):
                check_unions(m,n,k)
                unions += 1
    receipt = {"exact_queue_infinity_jet_shape_cases":cases, "rank_range":[2,12],
               "direct_unordered_matching_union_shape_cases":unions,
               "all_exact_comparisons":"passed"}
    Path(__file__).with_name("SIGNED_MEAN_INDEPENDENT_RECEIPT.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(receipt)


if __name__ == "__main__":
    main()
