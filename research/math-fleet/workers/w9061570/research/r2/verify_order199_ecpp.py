"""Verify a PARI ECPP chain by affine arithmetic and terminal Lucas certificates."""
from ast import literal_eval
from math import gcd, isqrt
from pathlib import Path
import sys


def probable(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor(n):
    if n == 1:
        return []
    if probable(n):
        return [n]
    if n % 2 == 0:
        return [2] + factor(n // 2)
    for c in range(1, n):
        x = y = 2
        while True:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(x - y, n)
            if 1 < d < n:
                return factor(d) + factor(n // d)
            if d == n:
                break
    raise ValueError("factor search exhausted")


def certify_small(n, proved):
    if n in proved:
        return
    if n < 2:
        raise ValueError("invalid base")
    if n < 10000:
        assert all(n % q for q in range(2, isqrt(n) + 1))
    else:
        fs = factor(n - 1)
        prod = 1
        for p in fs:
            certify_small(p, proved)
            prod *= p
        assert prod == n - 1
        for p in set(fs):
            assert next((a for a in range(2, n) if pow(a, n-1, n) == 1 and
                         gcd(pow(a, (n-1)//p, n)-1, n) == 1), None) is not None
    proved.add(n)


def multiply(n, a, point, scalar):
    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x, y = P
        u, v = Q
        if x == u:
            if (y + v) % n == 0:
                return None
            assert y == v
            num, den = 3*x*x + a, 2*y
        else:
            num, den = v-y, u-x
        assert gcd(den, n) == 1
        slope = num * pow(den, -1, n) % n
        X = (slope*slope - x - u) % n
        return X, (slope*(x-X)-y) % n
    out = None
    for bit in bin(scalar)[2:]:
        out = add(out, out)
        if bit == "1":
            out = add(out, point)
    return out


def verify(rows, expected):
    assert isinstance(rows, list) and rows[0][0] == expected
    proved = set()
    for n, t, s, a, (x, y) in reversed(rows):
        assert n > 3 and gcd(6, n) == 1 and t*t < 4*n and s > 0
        m = n + 1 - t
        assert m > 0 and m % s == 0
        q = m // s
        if not proved:
            assert q < 2**64
            certify_small(q, proved)
        assert q in proved and q > 1
        u = (q - 1)**2 + n
        assert (q+1)**2 > n and u*u > 4*(q+1)**2*n
        x, y, a = x % n, y % n, a % n
        b = (y*y - x*x*x - a*x) % n
        assert gcd(4*a**3 + 27*b*b, n) == 1
        R = multiply(n, a, (x, y), s)
        assert R is not None and multiply(n, a, R, q) is None
        proved.add(n)
    assert expected in proved
    return len(rows)


if __name__ == "__main__":
    N = (10**199 - 1) // (9*797*29453*2253079)
    depth = verify(literal_eval(Path(sys.argv[1]).read_text()), N)
    print(f"Complete {depth}-link ECPP chain for the 185-digit factor verified")
