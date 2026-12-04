"""Symbolic checks for the two-prime proof, and exact reciprocity checks."""

from itertools import product
from math import gcd

import sympy as sp


def verify_expansion():
    p, q, k, h, j = sp.symbols("p q k h j")
    left = k * (1 + p*h) * (1 + q*j)
    right = (k + 1) * (1 + (p - 1)*h) * (1 + (q - 1)*j) + k - 1
    ell, tee = p - k - 1, q - k - 1
    residual = (k*(k + 1) - ell*tee)*h*j - ell*h - tee*j - k
    assert sp.expand(left - right - residual) == 0

    # With Euler exponent one, the relation before setting q-1 to a multiple of h.
    assert sp.expand(residual.subs(j, 1) + q*(ell*h + 1) - k*p*h - 1) == 0
    print("Two symbolic polynomial identities verified.")


def odd_part(n):
    exponent = 0
    while n % 2 == 0:
        exponent += 1
        n //= 2
    return n, exponent


def check_general_criterion(k, q, f):
    a, u = odd_part(k - 1)
    b, v = odd_part(k + 1)
    t = sum(q**i for i in range(f + 1)) // 2
    assert gcd(t, a*b) == 1
    s0 = (t * (q if v == 1 else 1)) % 8
    left = sp.jacobi_symbol(t, a*b)
    right = (sp.jacobi_symbol(2, q)**u
             * sp.jacobi_symbol(2, s0)**(u + v)
             * sp.jacobi_symbol(-1, s0)**(1 + (a - 1)//2 + (b - 1)//2))
    assert left == right


def verify_reciprocity():
    # These four classes already incorporate primality to 2,3 and q=1 (mod 4).
    rows = {1: [], 5: [], 9: [], 13: []}
    for f, qmod in product(rows, (1, 13, 25, 37)):
        tmod = ((qmod + 1)//2) * ((f + 1)//2) % 8
        if sp.jacobi_symbol(-2, tmod) == sp.jacobi_symbol(2, qmod):
            rows[f].append(qmod)
    assert rows == {1: [1, 13], 5: [1, 13], 9: [25, 37], 13: [25, 37]}
    print("Exact residue table at k=3:", rows)

    count = 0
    for k in range(3, 10001, 2):
        p, q = (3*k + 1)//2, 3*k + 4
        if sp.isprime(p) and sp.isprime(q):
            check_general_criterion(k, q, 1)
            count += 1
    print("General Jacobi criterion tested on", count, "constructed examples.")


if __name__ == "__main__":
    verify_expansion()
    verify_reciprocity()
