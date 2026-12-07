"""Check a diagonal-sieve.json certificate using polynomial Frobenius and affine multiplication."""
import json
import math
import sys
from functools import lru_cache

D = 299856261311
GX, GY = 285979449, 4773017430913
O = None


def prime(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))


@lru_cache(None)
def curve(p):
    assert p >= 5 and prime(p) and D % p
    b = -27 * D * D * pow(4, -1, p) % p
    g = (GX % p, (GY + pow(2, -1, p)) % p)
    assert (g[1] ** 2 - g[0] ** 3 - b) % p == 0
    if p % 3 == 2:
        order = p + 1
    else:
        squares = bytearray(p)
        for y in range(p):
            squares[y * y % p] += 1
        order = 1 + sum(squares[(x * x % p * x + b) % p] for x in range(p))
    return order, g


def add(p, a, b):
    if a is O: return b
    if b is O: return a
    x, y = a
    u, v = b
    if x == u and (y + v) % p == 0: return O
    slope = (3 * x * x * pow(2 * y, -1, p) if x == u
             else (v - y) * pow(u - x, -1, p)) % p
    z = (slope * slope - x - u) % p
    return z, (slope * (x - z) - y) % p


def times(p, n, a):
    result = O
    while n:
        if n & 1:
            result = add(p, result, a)
        n //= 2
        a = add(p, a, a)
    return result


def trim(f, p):
    f = [c % p for c in f]
    while f and f[-1] == 0: f.pop()
    return f


def rem(f, g, p):
    f = trim(f, p)
    while len(f) >= len(g):
        c = f[-1] * pow(g[-1], -1, p) % p
        off = len(f) - len(g)
        for i, v in enumerate(g): f[off+i] -= c * v
        f = trim(f, p)
    return f


def product(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b): c[i+j] += u*v
    return c


@lru_cache(None)
def passes(p, po, n):
    _, g = curve(p)
    point = times(p, n, g)
    if point is O: return True
    q = (pow(point[0], 3, p) * pow(27*D*D, -1, p)) % p
    f = [(q-D*q*q) % p, -3*q % p, 0, 1]
    # gcd(f, T^p - T) has positive degree exactly when f has an F_p root.
    a, b, e = [1], [0, 1], p
    while e:
        if e & 1: a = rem(product(a, b), f, p)
        b = rem(product(b, b), f, p)
        e //= 2
    a += [0] * max(0, 2-len(a))
    a[1] -= 1
    a = trim(a, p)
    while a: f, a = a, rem(f, a, p)
    return len(f) > 1


def verify_step(row, L, multiplier, alive):
    p, order, po, after = row
    actual, g = curve(p)
    assert actual == order and L % order == 0 and order % po == 0
    # A period suffices for testing a coefficient modulo po.
    assert times(p, po, g) is O
    out = [j for j in alive if passes(p, po, (j*multiplier) % po)]
    assert len(out) == after
    return out


def verify(c):
    M = c['initial']
    assert M == 4324320
    alive = range(0, M, 3)
    for row in c['base']:
        alive = verify_step(row, M, 1, alive)
    assert alive == [0]
    for group in c['rounds']:
        ls = [row['l'] for row in group]
        assert len(set(ls)) == len(ls) and all(map(prime, ls))
        for row in group:
            l = row['l']
            alive = range(l)
            for step in row['steps']:
                alive = verify_step(step, l*M, M, alive)
            assert alive == [0]
        M *= math.prod(ls)
    assert M == int(c['modulus'])
    remaining = M
    for row in c['saturation']:
        l, p = row['prime'], row['p']
        order, g = curve(p)
        assert order == row['order'] and prime(l) and order % l == 0 and remaining % l == 0
        assert times(p, order // l, g) is not O
        while remaining % l == 0: remaining //= l
    assert remaining == 1
    forced = c['forcedPrimes']
    assert len(set(forced)) == len(forced) == c['forcedCount'] == 1773
    assert all(M % curve(p)[0] == 0 for p in forced)
    lower = 4*D*math.prod(forced)**3
    # Avoid relying on Python's digit limit in decimal conversion.
    digits = c['decimalDigitsOfMaxRatioBound']
    assert digits == 20585 and 10**(digits-1) <= lower < 10**digits
    J = 10**18 + 1
    exponent = M*M//(J*J)-70
    assert exponent == int(c['binaryExponentLowerBound']) and exponent > 10**127
    assert 8*3**6*D**2 < 10**27
    assert (3*D)**3*(1+54*D**2) < 2**210
    print(f"verified {len(c['base'])} base tests, {sum(len(r) for r in c['rounds'])} lifts, "
          f"{len(c['saturation'])} index witnesses, {len(forced)} forced reductions")
    print("max(u,v) > 2^(10^127)")


if __name__ == "__main__":
    with open(sys.argv[1] if len(sys.argv)>1 else "diagonal-sieve.json") as handle:
        verify(json.load(handle))
