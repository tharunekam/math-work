"""Coprime resultant support and generalized Pell projection for all positive marks."""
import json
from functools import lru_cache
from math import isqrt
from sympy import factorint, sqrt_mod
from exact import abc, marks
from middle_cf import solutions


@lru_cache(maxsize=16384)
def primes(n):
    return tuple(int(p) for p in factorint(n))


def admissible_prime(family, x, p):
    if x%p == 0:
        return False
    if p == 2:
        return any((1 + x*abc(family, k)[1])%2 == 0 for k in (0, 1))
    inv = pow(x, -1, p)
    if family == 1:
        return pow((-2-inv)%p,(p-1)//2,p) != p-1
    for s in sqrt_mod(5-4*inv, p, all_roots=True):
        k2 = ((3+s)*((p+1)//2))%p
        if pow(k2, (p-1)//2, p) != p-1:
            return True
    return False


def classes(family, x):
    factors = [x+1]
    if family == 1:
        factors.extend((x*x+x+1, x*x+3*x+1))
    else:
        factors.append(x**3+7*x*x+11*x+1)
    support = set().union(*(primes(v) for v in factors))
    choices = [1]
    for p in sorted(support):
        if admissible_prime(family, x, p):
            choices += [d*p for d in choices]
    modulus = 8 if x%8 == 0 else 4 if x%4 == 0 else 2 if x%2 == 0 else 1
    for d in choices:
        if d%modulus != 1%modulus:
            continue
        if all(p==2 or pow(d,(p-1)//2,p)==1 for p in primes(x)):
            yield d


def scan(x, family, max_k):
    recovered, count, projections, valid = {}, 0, 0, 0
    for d in classes(family, x):
        count += 1
        norm = d*(2*x+1 if family == 1 else 4-5*x)
        bound = max_k if family == 1 else 2*max_k**2-3
        rows = solutions(d*x, norm, bound)
        projections += len(rows)
        for y, v in rows:
            if family == 1:
                if y%d: continue
                k = v
            else:
                if y%(2*d): continue
                k = isqrt((v+3)//2)
                if 2*k*k-3 != v: continue
            if not 3 <= k <= max_k: continue
            _, b, c = abc(family, k)
            u = y//(d if family == 1 else 2*d)
            assert 1+b*x == d*u*u
            valid += 1
            tail = (x+1)*d*(1+c*x)
            t = isqrt(tail)
            if t*t == tail:
                assert (u*t)**2 == (1+x)*(1+b*x)*(1+c*x)
                recovered[k] = u*t
    expected = {k for k in range(3, isqrt(x+10)+5) if k <= max_k and x in marks(family,k)}
    assert expected <= recovered.keys(), (x, family, expected-recovered.keys())
    if x <= 512:
        direct = set()
        for k in range(3, min(151,max_k+1)):
            a,b,c=abc(family,k)
            q=(1+a*x)*(1+b*x)*(1+c*x)
            if isqrt(q)**2 == q: direct.add(k)
        assert direct == {k for k in recovered if k<=150}, (x,family,direct,recovered)
    return dict(x=x, family=family, classes=count, pell_points=projections, parameters=valid,
                known=sorted(expected), extra=[[k,w] for k,w in sorted(recovered.items()) if k not in expected])


if __name__ == '__main__':
    import sys
    start, end, exponent = map(int, sys.argv[1:])
    for x in range(start,end+1):
        for f in (1,2):
            print(json.dumps(scan(x,f,10**exponent),separators=(',',':')),flush=True)
