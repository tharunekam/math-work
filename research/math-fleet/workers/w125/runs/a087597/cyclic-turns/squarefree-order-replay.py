"""Certify the small squarefree kernels of 10**n - 1 using their full order."""
from array import array
from math import isqrt
import json


def least_factors(limit):
    factors = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for k in range(p * p, limit + 1, p):
                if factors[k] == k:
                    factors[k] = p
    return factors


def prime_factors(n, least):
    while n > 1:
        p = least[n]
        yield p
        while n % p == 0:
            n //= p


def classify(limit=1_000_000):
    least = least_factors(limit)
    probes = [p for p in range(7, 2000) if least[p] == p]
    exact_rows = []
    eligible = 0
    possible = 0
    max_exact_order = 0
    for s in range(7, limit + 1, 8):
        if s % 5 not in (1, 4):
            continue
        prime_set = list(prime_factors(s, least))
        if any(s % (p * p) == 0 for p in prime_set):
            continue
        eligible += 1
        phi = s
        for p in prime_set:
            phi -= phi // p
        n = phi
        for p in prime_factors(phi, least):
            while n % p == 0 and pow(10, n // p, s) == 1:
                n //= p
        if n < 3:
            continue
        for p in probes:
            if s % p == 0:
                continue
            residue = (pow(10, n, p) - 1) * s % p
            if pow(residue, (p - 1) // 2, p) == p - 1:
                break
        else:
            possible += 1
            max_exact_order = max(max_exact_order, n)
            q = 10**n - 1
            assert q % s == 0
            if isqrt(q // s) ** 2 == q // s:
                exact_rows.append([n, s])
    return dict(limit=limit, least_width=3, eligible_squarefree_parts=eligible,
                survivors_of_modular_sieve=possible, largest_exact_order=max_exact_order,
                exact_rows=sorted(exact_rows))


if __name__ == "__main__":
    print(json.dumps(classify(), indent=2, sort_keys=True))
