"""Verify every finite arithmetic case for cyclic subgroup orders through 36."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, gcd, isqrt, prod
import json


@cache
def primes(n):
    out = []
    p = 2
    while p*p <= n:
        if n%p == 0:
            out.append(p)
        while n%p == 0:
            n //= p
        p += 1
    if n>1:
        out.append(n)
    return out


@cache
def divisors_squarefree(n):
    ds = [1]
    for p in primes(n):
        ds += [x*p for x in ds]
    return tuple(ds)


@cache
def order(n):
    assert gcd(n,10)==1
    k = 1
    x = 10%n
    while x!=1:
        x = 10*x%n
        k += 1
    return k


@cache
def large_exclusion(s):
    """Paper's alternatives for n>=15, indexed by a candidate squarefree part."""
    ds = divisors_squarefree(s)
    f = order(s)
    plus_classes = [d for d in ds if 1 < d < s and d%24==17 and d%5 in (1,4)]
    if f%2==0:
        two_part = f & -f
        plus = prod(p for p in primes(s) if order(p) & -order(p) == two_part)
        if plus not in plus_classes:
            return 'even order and assigned plus factor'
    if f%5==0 and not plus_classes:
        return 'order divisible by five'
    if (f%3==0 or s%3==0) and not any(d%24==19 and d%5 in (2,3) for d in ds):
        return 'order or kernel divisible by three'
    if s==239:
        assert not plus_classes
        ell = 7
        assert f%ell==0 and order(ell)%2==0
        assert [d for d in ds if d%8==7] == [s]
        return 'odd-width cyclotomic factor'
    raise AssertionError(('unresolved unbounded case',s))


def replay():
    for ell in (7,):
        h = (ell-1)//2
        c = [Fraction(comb(2*i,i),4**i) for i in range(h+1)]
        c2 = [sum(c[i]*c[j-i] for i in range(h+1) if 0<=j-i<=h)
              for j in range(2*h+1)]
        assert c2[:h+1]==[1]*(h+1) and all(0<x<1 for x in c2[h+1:])
        den = max(v.denominator for v in c)
        assert all((v*den).denominator==1 for v in c) and (c[-1]*den)%2==1
        assert den<=1024
    exceptions = []
    all_s = set()
    for m in range(1,37):
        candidates = {s for total in range(1,9*m+1)
                      for s in divisors_squarefree(m*total)
                      if s>=111 and s%8==7 and s%5 in (1,4)}
        all_s.update(candidates)
        for n in range(3,15):
            if m*n<=100:
                continue
            q = 10**n-1
            for s in candidates:
                if q%s==0 and isqrt(q//s)**2==q//s:
                    exceptions.append([m,n,m*n,s])
    assert exceptions == [[33,4,132,1111],[34,3,102,111],[35,3,105,111],[36,3,108,111]]
    reasons = Counter(large_exclusion(s) for s in all_s)
    return dict(grid_orders=[1,36],distinct_candidate_squarefree_parts=len(all_s),
                unbounded_exclusion_counts=dict(reasons),
                finite_widths_beyond_100=exceptions)


if __name__ == '__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
