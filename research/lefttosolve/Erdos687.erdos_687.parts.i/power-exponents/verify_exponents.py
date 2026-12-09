"""Derive all-exponent equality conditions using discrete logarithms at each small prime."""
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from math import gcd, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def factors(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            out[p] = out.get(p, 0) + 1
        p += 1
    if n > 1:
        out[n] = 1
    return out


@cache
def log_table(p):
    factors_of_order = factors(p - 1)
    if p == 2:
        return {1: 0}
    g = next(t for t in range(2, p) if all(pow(t, (p-1)//l, p) != 1 for l in factors_of_order))
    return {pow(g, j, p): j for j in range(p-1)}


def restrictions(fixed):
    result = {}
    for p,r in fixed:
        if r in (0,1):
            continue
        j = log_table(p)[r]
        for l, a in factors(p-1).items():
            val = 0
            while j % (l**(val+1)) == 0:
                val += 1
            if val < a:
                result[l] = min(result.get(l, val), val)
    return result


def supplies(A, B):
    return all(l in B and B[l] <= val for l,val in A.items())


def check():
    ordinary = json.loads((HERE.parent / "square-restricted-jacobsthal" / "ordinary-starts.json").read_text())
    laws = json.loads((HERE / "power-exponents.json").read_text())
    ordinary["1"] = [[]]
    boxes = 0
    for k, starts in ordinary.items():
        conditions = [restrictions(start) for start in starts]
        minimal = []
        for C in conditions:
            if any(supplies(A, C) for A in minimal):
                continue
            minimal = [A for A in minimal if not supplies(C, A)]
            minimal.append(C)
        assert all(not v for C in minimal for v in C.values())
        moduli = sorted(prod(C) for C in minimal)
        assert moduli == sorted(map(int, laws[k]["coprime_to_one_of"])), k
        density = Fraction(0)
        for i in range(1, len(minimal)+1):
            for chosen in combinations(minimal, i):
                primes = set().union(*chosen)
                density += (-1)**(i-1) * prod((Fraction(p-1, p) for p in primes), start=Fraction(1))
        assert str(density.numerator) == laws[k]["density"][0]
        assert str(density.denominator) == laws[k]["density"][1]
        for e in range(1,201):
            direct = any(all(r == 0 or pow(r, (p-1)//gcd(e,p-1),p) == 1 for p,r in c) for c in starts)
            assert direct == any(gcd(e,m)==1 for m in moduli), (k,e)
        boxes += len(moduli)
    assert len(laws) == 43 and boxes == 57
    print(f"43 ranks, {boxes} irredundant coprimality conditions, 8600 independent exponent comparisons")


if __name__ == "__main__":
    check()
