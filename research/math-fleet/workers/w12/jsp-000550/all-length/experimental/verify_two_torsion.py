#!/usr/bin/env python3
"""Exact good-prime certificates of irreducibility of all seven genus-two sextics."""
import hashlib
import json
import math
from pathlib import Path


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim([v % p for v in a])
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        z = a[-1] * inv
        k = len(a) - len(b)
        for j, v in enumerate(b):
            a[k+j] = (a[k+j] - z*v) % p
        trim(a)
    return a


def gcd(a, b, p):
    while b:
        a, b = b, remainder(a, b, p)
    return [v * pow(a[-1], -1, p) % p for v in a]


def mul(a, b, f, p):
    c = [0] * (len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i+j] += v*w
    return remainder(c, f, p)


def power(a, n, f, p):
    w = [1]
    while n:
        if n % 2:
            w = mul(w, a, f, p)
        a = mul(a, a, f, p)
        n //= 2
    return w


def main():
    assert 47500**2-4*3125*82944 == 2**4 * 5**5 * 29**3
    result = {}
    for a, b, p in [(1,2,7),(1,3,7),(1,4,7),(1,6,11),(1,12,7),(2,3,7),(3,4,11)]:
        f = [z % p for z in (9*b*b,16*a*b,0,-50*a*b,0,16*a*b,9*a*a)]
        assert f[-1]
        residues = []
        for j in (1, 2, 3):
            z = power([0,1], p**j, f, p)
            while len(z)<2:
                z.append(0)
            z[1] = (z[1]-1) % p
            z = trim(z)
            assert gcd(f, z, p) == [1]
            residues.append(z)
        result[f'{b}/{a}'] = dict(prime=p, polynomial_low_to_high=f,
                                    remainders_X_to_pj_minus_X=residues)
    source = Path(__file__)
    print(json.dumps(dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                          cases=result), indent=2))


if __name__ == '__main__':
    main()
