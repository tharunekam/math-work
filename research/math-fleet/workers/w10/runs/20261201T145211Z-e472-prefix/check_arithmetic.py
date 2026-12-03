from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm, prod
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def nextprime(n):
    while not prime(n):
        n += 1
    return n


def factors(n):
    return [p for p in range(2, n + 1) if n % p == 0 and prime(p)]


def crt(rows):
    M = prod(p for p, _, _ in rows)
    return (M, *(sum((M // p) * pow(M // p, -1, p) * row[i]
                      for row in rows for p in [row[0]]) % M for i in (1, 2)))


def local(prefix, L):
    rows = []
    b = 3
    for p in prefix:
        b = nextprime(b)
        while (p - 1) % b == 0:
            b = nextprime(b + 1)
        rows.append((b, 1, 1 - p))
        b += 1
    u = nextprime(max(b, L + 2, 3))
    v = nextprime(u + 1)
    rows += [(u, 2, -(L + 1)), (v, 1, pow(2, -1, v)), (2, 1, 1)]
    M, r, q = crt(rows)
    d = r - 1
    assert all(r % p == a % p and q % p == b % p for p, a, b in rows)
    assert gcd(r, M) == 1 and all(gcd(q + t*d, M) == 1 for t in range(L + 1))
    assert all((q + t*d + p - 1) % row[0] == 0
               for p, row in zip(prefix, rows) for t in range(L + 1))
    assert (q + (L + 1)*d) % u == 0
    assert all((2*q + (L + j)*d - 1) % v == 0 for j in range(L + 1))
    return {"prefix": prefix, "L": L, "modulus": M, "r_residue": r, "q_residue": q}


def sieve(h, z, self_source=False):
    D = [d for d in range(1, z + 1) if prod(factors(d)) == d]
    def nu(p):
        return 1 if p == 2 or (not self_source and h % p == 0) else 2
    def roots(d):
        return prod(nu(p) for p in factors(d))
    def mu(d):
        return (-1)**len(factors(d))
    a = {d: Q(roots(d), d) for d in D}
    g = {d: prod((Q(nu(p), p-nu(p)) for p in factors(d)), start=Q(1)) for d in D}
    G = sum(g.values())
    y = {d: mu(d)*g[d]/G for d in D}
    lam = {d: sum(mu(r//d)*y[r] for r in D if r % d == 0)/a[d] for d in D}
    assert lam[1] == 1 and all(abs(lam[d]) <= d for d in D)
    assert all(y[r] == sum(lam[d]*a[d] for d in D if d % r == 0) for r in D)
    direct = sum(lam[d]*lam[e]*Q(roots(lcm(d,e)), lcm(d,e)) for d,e in product(D,repeat=2))
    assert direct == sum(y[r]**2/g[r] for r in D) == 1/G
    for p in [2, 3, 5, 7, 11, 13, 17, 19]:
        assert sum((x*(2*x-1 if self_source else x+h)) % p == 0 for x in range(p)) == nu(p)
    return {"h": h, "z": z, "self_source": self_source, "G": str(G), "Q": str(direct)}


print(json.dumps({"crt": [local(A, L) for A in ([], [2], [3,5,7], [2,3,5,11,17]) for L in (0,1,4,9)],
                  "sieve": [sieve(h,z) for h in (2,6,30,210) for z in (5,10,20)] + [sieve(2,z,True) for z in (5,10,20)],
                  "scope": "Exact diagnostic arithmetic only; not a Lean run, independent review, or proof of infinitude."}, indent=2))
