"""Certify the first failure of equality of packing and hitting numbers for eligible odd residuals."""

from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import json
import sys


def factors(n):
    primes = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            primes.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n != 1:
        primes.append(n)
    return frozenset(primes)


def eligible_shifts(limit):
    fib = [0, 1]
    while fib[-1] <= limit:
        fib.append(fib[-1] + fib[-2])
    return sorted({a + b*b for a in fib[2:] for b in fib[2:]
                   if (a % 2 or b % 2) and a + b*b <= limit})


def residuals(n, shifts):
    return [n-h for h in shifts if h+3 <= n and (n-h) % 2]


def primal_dual(values):
    supports = {v: factors(v) for v in values}
    minimal = []
    for v in sorted(values, key=lambda a: (len(supports[a]), a)):
        if not any(supports[w] <= supports[v] for w in minimal):
            minimal.append(v)
    single = [v for v in minimal if len(supports[v]) == 1]
    rest = tuple(v for v in minimal if len(supports[v]) > 1)

    @lru_cache(None)
    def pack(rows):
        if not rows:
            return ()
        v, *other = rows
        chosen = (v,) + pack(tuple(w for w in other if gcd(v, w) == 1))
        return max(chosen, pack(tuple(other)), key=len)

    @lru_cache(None)
    def hit(rows):
        if not rows:
            return ()
        return min(((p,) + hit(tuple(w for w in rows if w % p))
                    for p in sorted(supports[rows[0]])), key=len)

    return sorted((*single, *pack(rest))), sorted(([next(iter(supports[v])) for v in single] + list(hit(rest))))


def validate(n, shifts, certificate):
    values = residuals(n, shifts)
    primal = certificate["pairwise_coprime_residuals"]
    dual = certificate["hitting_primes"]
    assert len(primal) == len(set(primal)) and set(primal) <= set(values)
    assert all(gcd(a,b) == 1 for a,b in combinations(primal,2))
    assert len(dual) == len(set(dual))
    assert all(p > 1 and all(p % k for k in range(2,isqrt(p)+1)) for p in dual)
    assert all(any(v % p == 0 for p in dual) for v in values)
    if n < 443:
        assert len(primal) == len(dual)
        return
    assert n == 443 and (len(primal),len(dual)) == (14,15)
    forced = [41,269,271,353,379,397,421,431,433,439]
    stars = [3,5,7]
    triangle = [11,19,23]
    assert set(forced) <= set(values)
    assert all(factors(p) == {p} for p in forced)
    # Thirteen common-divisor classes absorb at most thirteen members of a packing.
    # All other residuals have two out of three fixed prime divisors and pack at most once.
    assert all(any(v % p == 0 for p in forced + stars)
               or sum(v % p == 0 for p in triangle) >= 2 for v in values)
    # These lower-bound obligations force ten plus three plus two divisors in any cover.
    lower = [201,415,413]
    triangle_values = [209,253,437]
    assert set(lower + triangle_values) <= set(values)
    assert all(gcd(a,b) == 1 for a,b in combinations(forced + lower,2))
    assert all(gcd(a,b) == 1 for a in forced + lower for b in triangle_values)
    assert gcd(*triangle_values) == 1


def main(path):
    shifts = eligible_shifts(443)
    cert = {}
    for n in range(444):
        primal, dual = primal_dual(residuals(n,shifts),)
        row = {"pairwise_coprime_residuals": primal, "hitting_primes": dual}
        validate(n,shifts,row)
        cert[n] = row
    with open(path, "w") as out:
        json.dump(cert,out,separators=(",",":"))
        out.write("\n")
    print("Verified matching primal and dual certificates for every n from 0 through 442.")
    print("n=443 has packing number 14 and hitting number 15.", cert[443])


if __name__ == "__main__":
    main(sys.argv[1])
