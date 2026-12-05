"""Exact residual certificate for the candidate support {2,7,17}."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from functools import reduce

BASES = (2, 17, 7)
EARLY = frozenset((5, 29, 113, 137))
LATE = EARLY | {197, 239, 257}
GOAL = F(3, 4)
UPPER = GOAL + F(1, 4*prod(EARLY))
CUT = 10**7
BAD = 2381


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x)+1))


def catalog():
    ps = []
    mass = F(17*7, 16*6)
    q = 2
    while q <= CUT:
        v = q
        while v <= CUT:
            d = v
            while d <= CUT:
                mass -= F(1, d)
                if d+1 not in (3, 7, 17) and prime(d+1):
                    ps.append(d+1)
                d *= 7
            v *= 17
        q *= 2
    assert len(ps) == len(set(ps))
    return sorted(ps), mass


def factors(n):
    result = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n != 1:
        result.append(n)
    return result


def chart(p):
    divisors = factors(p-1)
    g = next(t for t in range(2,p) if all(pow(t,(p-1)//q,p) != 1 for q in divisors))
    width = isqrt(p-1)+1
    baby = {pow(g,j,p): j for j in range(width)}
    stride = pow(g, -width, p)
    logs = []
    for x in BASES:
        y = x % p
        for i in range(width+1):
            if y in baby:
                exponent = (i*width+baby[y]) % (p-1)
                assert pow(g,exponent,p) == x % p
                logs.append(exponent)
                break
            y = y*stride % p
        else:
            raise AssertionError((p,x))
    common = reduce(gcd, logs, p-1)
    return (p-1)//common, tuple(z//common for z in logs)


def rejected(exponents, modulus, charts):
    x,y,z = exponents
    return frozenset(p for p,(order,(a,b,c)) in charts.items()
                     if (a*x+b*y+c*z) % gcd(order,modulus))


def bounds(ps, tail, fixed, excluded, branch_limit):
    if fixed & excluded:
        return []
    cap = prod((F(p-1,p) for p in fixed), start=F(1))
    optional = [p for p in ps if p not in fixed|excluded]
    minimum_tail = (1-tail)*prod((F(p-1,p) for p in optional), start=F(1))
    states = [(cap, frozenset())]
    for p in optional:
        if p > branch_limit:
            break
        f = F(p-1,p)
        minimum_tail /= f
        states = [(value, picks) for upper, chosen in states
                  for value,picks in ((upper,chosen),(upper*f,chosen|{p}))
                  if value > GOAL and value*minimum_tail <= UPPER]
        if not states:
            return []
    return [chosen for upper,chosen in states
            if upper>GOAL and upper*minimum_tail<=UPPER]


def fixed_paths(charts, modulus, excluded, known):
    return frozenset(p for p,(order,_) in charts.items()
                     if p not in excluded and modulus % order == 0) | known


def main():
    ps, remaining = catalog()
    assert prime(BAD) and BAD-1 == 2**2*5*7*17
    charts = {p: chart(p) for p in ps+[BAD]}
    assert len(ps) == 38
    assert not bounds(ps, remaining, EARLY, {197,239}, 0)
    # With T=b=2c (mod 7), either row has a nonzero coefficient of c.
    for p in (197,239):
        k, (a,b,c) = charts[p]
        assert k%7==0 and (2*a+2*b+c)%7
    assert charts[BAD][0] == 476
    print("prime count",len(ps),"tail",remaining)
    first = []
    for v in product(range(17),repeat=3):
        if any(v) and next(a for a in v if a) != 1:
            continue
        excluded = rejected(v,17,charts)
        fixed = fixed_paths(charts,28*17,excluded,EARLY)
        if BAD in fixed or EARLY & excluded:
            continue
        for picked in bounds(ps,remaining,fixed,excluded,353):
            first.append((v, fixed|picked))
    assert first == [((1,15,4), LATE)]
    print("unique projective direction",first[0][0],"forced primes",sorted(LATE))

    def signatures(modulus, exponents):
        choices = set()
        for v in exponents:
            mask = rejected(v,modulus,charts)
            if not mask & LATE:
                choices.add(mask)
        return choices

    twos = signatures(256, product(range(0,256,4),range(0,256,16),range(0,256,4)))
    sevens = signatures(49,product(range(0,49,7),repeat=3))
    seventeens = rejected((1,15,4),17,charts)
    inspected = 0
    for u in twos:
        for v in sevens:
            excluded = u|v|seventeens
            fixed = fixed_paths(charts,256*49*17,excluded,LATE)
            if BAD in fixed:
                continue
            inspected += 1
            assert not bounds(ps, remaining, fixed, excluded, CUT+1)
    print("2-signatures",len(twos),"7-signatures",len(sevens),
          "cells inspected",inspected,"survivors",0)
    assert (len(twos),len(sevens),inspected) == (40,8,320)


if __name__ == "__main__":
    main()
