"""Enumerate rational squared-shell radii meeting a nonrational unit-host chord.

Mann's theorem and the independent argument in rational-shell-spectrum.md
restrict the chord order to divisors of 90, 120 or 210. All remaining operations
use exact integer or rational polynomial coordinates in a cyclotomic field.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, lcm
import json
from pathlib import Path


def divisors(n):
    return [d for d in range(1, n+1) if n%d == 0]


@lru_cache(None)
def phi(n):
    return sum(gcd(n, j)==1 for j in range(1, n+1))


def divide_monic(a, b):
    x = a[:]
    q = [0]*(len(a)-len(b)+1)
    for j in reversed(range(len(q))):
        c = x[j+len(b)-1]
        q[j] = c
        for i, v in enumerate(b):
            x[j+i] -= c*v
    assert not any(x)
    return q


@lru_cache(None)
def cyclotomic(n):
    p = [-1]+[0]*(n-1)+[1]
    for d in divisors(n)[:-1]:
        p = divide_monic(p, cyclotomic(d))
    return p


@lru_cache(None)
def traces(n):
    """The exact vectors of z^j+z^-j in the ordinary power basis."""
    f = cyclotomic(n)
    a = [1]+[0]*(len(f)-2)
    seq = []
    for _ in range(n):
        seq.append(a)
        z = a[-1]
        a = [-f[0]*z]+[a[i-1]-f[i]*z for i in range(1,len(a))]
    assert a == seq[0]
    return [tuple(x+y for x,y in zip(seq[j],seq[-j])) for j in range(n)]


def rational_sqrt(x):
    if x < 0:
        return None
    p, q = isqrt(x.numerator), isqrt(x.denominator)
    return F(p,q) if p*p == x.numerator and q*q == x.denominator else None


def physical(a, h):
    if h <= 0 or a+2 <= 0:
        return None
    delta = rational_sqrt((a+2)**2-4*h)
    if delta is None:
        return None
    k,l = (a+2-delta)/2, (a+2+delta)/2
    return (k,l) if (k,l)!=(1,1) else None


def solve_coordinates(x, x2, y):
    """Solve (x+a)^2 = h*y for a,h rational, then recover the two radii."""
    i = next(i for i in range(1,len(x)) if x[i])
    j = next((j for j in range(1,len(x)) if x[i]*x2[j]!=x[j]*x2[i]),None)
    if j is not None:
        den = x[i]*x2[j]-x[j]*x2[i]
        b = y[i]*x2[j]-y[j]*x2[i]
        c = x[i]*y[j]-x[j]*y[i]
        a0 = den*y[0]-b*x[0]-c*x2[0]
        if c*den <= 0 or b*b != 4*a0*c:
            return []
        if any(den*y[t]!=b*x[t]+c*x2[t] for t in range(1,len(x))):
            return []
        possible = [physical(F(b,2*c), F(den,c))]
    else:
        den = x[i]
        a0,b = den*y[0]-y[i]*x[0], y[i]
        if any(den*y[t]!=b*x[t] for t in range(1,len(x))):
            return []
        d1 = F(x2[i],den)
        d0 = x2[0]-d1*x[0]
        if b:
            rad = rational_sqrt(a0*a0-b*(b*d0-a0*d1))
            if rad is None:
                return []
            candidates = {F(a0+rad,b), F(a0-rad,b)}
            possible = [physical(a,den*(d1+2*a)/b) for a in candidates]
        elif a0:
            a = -d1/2
            possible = [physical(a,den*(d0+a*a)/a0)]
        else:
            # x=-a would force the host chord trace to be rational.
            possible = []
    return [z for z in possible if z is not None]


def main():
    orders = sorted({n for j in (90,120,210) for n in divisors(j) if phi(n)>2})
    found, sizes = set(), {}
    for n in orders:
        bound = 2*phi(n)
        # If w is the squared angular direction, w+w^-1 lies in Q(z_n).
        # Consequently the compositum has relative degree at most two.
        candidate_L = [L for L in range(n, 2*bound*bound+1, n) if phi(L)<=bound]
        count = 0
        for L in candidate_L:
            T = traces(L)
            x = T[L//n]
            x2 = list(T[(2*(L//n))%L])
            x2[0] += 2
            for q in divisors(L):
                if lcm(n,q)!=L:
                    continue
                for j in range(q//2+1):
                    if gcd(j,q)!=1:
                        continue
                    y = list(T[(j*(L//q))%L])
                    y[0] += 2
                    count += 1
                    for k,l in solve_coordinates(x,x2,y):
                        found.add((n,q,j,str(k),str(l)))
        sizes[n]=count
    print(json.dumps({"directions_examined":sum(sizes.values()),
        "directions_per_chord_order":sizes,"chord_orders_with_matches":sorted({r[0] for r in found}),
        "columns":["unit_chord_order","squared_relative_direction_order","relative_exponent_up_to_sign",
                   "smaller_squared_radius","larger_squared_radius"],
        "matches_with_canonical_chord_exponent_one":sorted(found)},indent=2))


if __name__ == "__main__":
    main()
