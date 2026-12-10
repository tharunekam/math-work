from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, prod


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def mu(n):
    s = 1
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            s = -s
    return -s if n > 1 else s


def primitive(d, q):
    G = lucas if d % 2 else fib
    ds = [e for e in range(1, q + 1) if q % e == 0]
    a = prod(G(d*e) for e in ds if mu(q//e) == 1)
    b = prod(G(d*e) for e in ds if mu(q//e) == -1)
    z, r = divmod(a, b)
    assert r == 0 and z > 0
    return z


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


qs = (5, 7, 35, 49, 55, 77, 121, 143, 343, 539, 1001)
vals = []
for d in (1, 2, 3, 6, 15, 30):
    for q in qs:
        z = primitive(d, q)
        v = sum(gcd(i, q) == 1 for i in range(1, q + 1))
        assert z * 1000 ** (d*v) < 2 * 1619 ** (d*v)
        vals.append((d, q, hex(z)))
print('all-core primitive rows', len(vals))
print('quotient digest', sha256(repr(sorted(vals)).encode()).hexdigest())

small = {
    5: [11,31], 7: [29,211], 11: [199,9901], 13: [79,521,859],
    17: [919,3469,3571], 19: [229,9349,95419], 23: [139,461,691,1485571],
    29: [59,349,19489,947104099], 31: [63799,3010349,35510749],
    35: [71,911,21211,767131], 55: [11,331,39161,51164521,1550853481],
}
for q, ps in small.items():
    assert all(prime(p) for p in ps)
    assert prod(ps) == primitive(3, q)
    v = sum(gcd(i, q) == 1 for i in range(1, q + 1))
    if q in (5, 7):
        assert len(ps) == 2 and v >= 4
    else:
        assert 4 * len(ps) <= v
print('D=6 exact small quotient factorizations', len(small))
print('small counts', [(q,len(ps)) for q,ps in small.items()])
for V, B in ((36,444),(60,1540),(48,520)):
    assert B * 1000**12 * V**8 > 1619**12 * (V+1)**8
L = 719
V = (L-1)**2
B = L*L*V//24
assert B * 1000**48 * V**8 > 1619**48 * (V+1)**8
print('D=12 threshold', L, V, B)
for t in range(16,1001):
    assert t**4 <= 2**t
for d in range(1,1001):
    C = max(3,(14*d+52)//33)
    assert 33*C >= 14*d+20
print('all-core coefficient checks', 1000)

cores = {
    6: [], 12: [], 18: [19], 24: [3], 30: [11,31], 36: [17,19],
    48: [3,7,23], 60: [5,11,31,61], 72: [3,17,19,107],
    84: [13,29,211,421], 96: [3,7,23,47,1103],
    120: [3,5,11,31,41,61,2521], 144: [3,7,17,19,23,107,103681],
    180: [5,11,17,19,31,61,181,541,109441],
    240: [3,5,7,11,23,31,41,61,241,2161,2521,20641],
    360: [3,5,11,17,19,31,41,61,107,181,541,2521,109441,10783342081],
}
rows = []
for D, ps in cores.items():
    d = D//2
    n = lucas(d) if d%2 else fib(d)
    for p in [2] + ps:
        assert prime(p) and n%p == 0
        while n%p == 0:
            n //= p
    assert n == 1
    units = [u for u in range(D) if gcd(u,D) == 1]
    masses = []
    for m in (6,2):
        hits = 0
        for p in ps:
            hist = Counter(fib(m*u)%p for u in units)
            hist.pop(0,None)
            hits += max(hist.values(),default=0)
        masses.append(Fraction(hits,len(units)))
    rows.append((D,*map(str,masses)))
print('core profiles (D, odd, even)', rows)
print('both parities eligible', [D for D,a,b in rows if Fraction(a)<3 and Fraction(b)<3])
print('even only eligible', [D for D,a,b in rows if Fraction(a)>=3 and Fraction(b)<3])
