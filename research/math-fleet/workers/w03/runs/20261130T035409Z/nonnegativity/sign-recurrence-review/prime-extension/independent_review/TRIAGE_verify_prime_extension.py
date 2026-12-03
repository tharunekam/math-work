#!/usr/bin/env python3
"""Targeted exact boundary fixtures from literal Mobius products.

This is not a degree/prime scan or a proof of any sign conjecture.
It never modifies author files or invokes Lean or the network.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
import json


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def primes(n):
    return [p for p in divisors(n) if p > 1 and len(divisors(p)) == 2]


def mu(n):
    ps = primes(n)
    return 0 if any(n % (p*p) == 0 for p in ps) else (-1)**len(ps)


def mul(a, b, degree):
    return [sum((a[j]*b[k-j] for j in range(k+1)), F(0))
            for k in range(degree+1)]


@lru_cache(None)
def hs(d, degree):
    c = [F(1)] + [F(0)]*degree
    for j in divisors(d):
        sign = mu(d//j)
        if not sign or j > degree:
            continue
        factor = [F(1)] + [F(0)]*degree
        if sign == 1:
            factor[j] = -1
        else:
            for k in range(j, degree+1, j):
                factor[k] = 1
        c = mul(c, factor, degree)
    inv = [F(1)] + [F(0)]*degree
    for k in range(1, degree+1):
        inv[k] = -sum(c[j]*inv[k-j] for j in range(1, k+1))
    assert mul(c, inv, degree) == [F(1)] + [F(0)]*degree
    h = [(a+b)/2 for a, b in zip(c, inv)]
    h[0] -= 1
    s = [(a-b)/2 for a, b in zip(c, inv)]
    return h, s


@lru_cache(None)
def average(L, k):
    D = prod((F(p+1, p) for p in primes(L)), start=F(1))
    H = sum((hs(d, k)[0][k]/d for d in divisors(L)), F(0))/D
    T = sum((mu(d)*hs(d, k)[1][k]/d for d in divisors(L)), F(0))/D
    return H, T


def main():
    # Same nonsquarefree L, with constant, linear, and radical-sensitive shifts.
    fixtures = []
    L, p = 9, 11
    for n in (11, 12, 17):
        k = n-p
        H, T = average(L*p, n)
        base_H, base_T = average(L, n)
        expected_H = base_H + average(L, k)[1]/(p+1)
        expected_T = base_T + (average(3, k)[0]+(n == p))/(p+1)
        assert (H, T) == (expected_H, expected_T)
        fixtures.append({"L":L,"p":p,"n":n,"H_change":str(H-base_H),
                         "T_change":str(T-base_T)})
    assert average(9, 6)[0] != average(3, 6)[0]
    assert average(9, 1)[1] == -1
    assert average(9, 0)[1] == 0
    assert average(99, 11)[1]-average(9, 11)[1] == F(1, 12)

    # Actual m=6 has two upper-half primes and a nonsquarefree old modulus.
    old, new, n = 45, 3465, 12
    tau5, tau1 = average(15, 5)[1], average(1, 1)[1]
    correction = tau5/F(8) + tau1/F(12)
    assert average(new, n)[0] == average(old, n)[0]+correction
    for first, second in ((7, 11), (11, 7)):
        current = old
        total = average(old, n)[0]
        for p in (first, second):
            k = n-p
            Pk = 15 if k == 5 else 1
            assert average(current, k)[1] == average(Pk, k)[1]
            total += average(current, k)[1]/(p+1)
            current *= p
            assert total == average(current, n)[0]
        assert current == new
    print(json.dumps({"status":"PASS_TARGETED_EXACT_BOUNDARIES",
        "nonsquarefree_fixtures":fixtures,
        "radical_sensitive_H_L6":str(average(9,6)[0]),
        "radical_sensitive_H_radL6":str(average(3,6)[0]),
        "actual_m6":{"old_modulus":old,"new_modulus":new,
            "new_primes":[7,11],"tau5":str(tau5),"tau1":str(tau1),
            "total_correction":str(correction),"both_orders_verified":True},
        "range_scan":False,"kernel_checked":False,"sign_claim":False},
        indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
