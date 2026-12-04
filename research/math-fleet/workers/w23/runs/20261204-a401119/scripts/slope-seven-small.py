#!/usr/bin/env python3
"""Independent finite witnesses for slope seven; python3, no external libraries."""
import json
from math import gcd


def rem(a, f):
    while a.bit_length() >= f.bit_length():
        a ^= f << (a.bit_length() - f.bit_length())
    return a


def pgcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def poly_mul(a, b):
    t = 0
    while b:
        if b & 1:
            t ^= a
        a, b = a << 1, b >> 1
    return t


def power(a, k, mul):
    u = 1
    while k:
        if k & 1:
            u = mul(u, a)
        a, k = mul(a, a), k >> 1
    return u


def verify(m, f, expected_p, hs):
    assert m in (2, 4, 8) and f.bit_length() == m + 1
    q = 1 << m
    mul = lambda a, b: rem(poly_mul(a, b), f)
    pw = lambda a, k: power(a, k, mul)
    # Rabin irreducibility: the only distinct prime divisor of m is 2.
    assert pw(2, q) == 2 and pgcd(pw(2, 1 << (m // 2)) ^ 2, f) == 1

    def tr(a):
        t = 0
        for _ in range(m):
            t, a = t ^ a, mul(a, a)
        assert t in (0, 1)
        return t

    def inv(a):
        assert a
        x = pw(a, q - 2)
        assert mul(x, a) == 1
        return x

    eta = next(a for a in range(1, q) if tr(a) == 1)
    # K[U]/(U^2+U+eta), packed as a|(b<<m), valid since Tr(eta)=1.
    def ext(x, y):
        a, b, c, v = x % q, x // q, y % q, y // q
        bv = mul(b, v)
        return (mul(a, c) ^ mul(eta, bv)) | ((mul(a, v) ^ mul(b, c) ^ bv) << m)

    epw = lambda x, k: power(x, k, ext)
    b = mul(expected_p, expected_p)
    t = (7 - 1) // 2
    d = t * (q - 1) - 1
    assert gcd(d, q*q-1) == 1 and (d + 1) % (q-1) == (d + 7) % (q+1) == 0
    assert len(set(hs)) == len(hs) and expected_p != 0
    pairs = []
    for h in hs:
        assert 0 < h < q and tr(inv(h)) == 1
        assert pw(h, 4) ^ pw(h, 3) ^ h == expected_p
        a0 = inv(pw(h, 2)) ^ eta
        rr = next(z for z in range(q) if pw(z, 2) ^ z == a0)
        w = ext(h, q | rr)
        assert epw(w, 2) ^ ext(h, w) ^ 1 == 0 and epw(w, q + 1) == 1
        den = epw(w, 2) ^ 1
        x = epw(den, q*q - 2)
        assert ext(den, x) == 1 and epw(x, q) == x ^ 1 and x >= q
        pairs.append((x, x ^ 1))
    if len(pairs) == 2:
        assert tr(inv(b)) == 0
        z = next(z for z in range(2, q) if pw(z, 2) ^ z == inv(b))
        pairs.append((z, z ^ 1))
    pts = sorted({z for pair in pairs for z in pair})
    assert len(pts) == 6
    vals = [epw(z, d) ^ epw(z ^ 1, d) for z in pts]
    assert vals == [b] * 6
    return dict(m=m, modulus=f, eta=eta, exponent=d, slope=7, output=b,
                sqrt_output=expected_p, h=hs, base_trace_inverse_output=tr(inv(b)),
                six_distinct_inputs=pts, all_six_full_derivatives=vals)


if __name__ == "__main__":
    print(json.dumps([verify(2, 7, 1, [2, 3]), verify(4, 19, 9, [2, 10]),
                      verify(8, 285, 34, [40, 87, 233])], indent=2))
