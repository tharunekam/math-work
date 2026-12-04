"""Certify complete-center searches for specified proper-power ratios in Erdos 677.

Uses only Python's standard library and integer/rational arithmetic. For the
proof that the computed cutoff is exhaustive, see POWER_RATIO_DESCENT.md.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, prod
import json
from pathlib import Path


def mul(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def power(p, h):
    r = [Q(1)]
    for _ in range(h):
        r = mul(r, p)
    return r


def polynomial_data(k, h):
    shifts = (range(-(k//2), k//2+1) if k % 2
              else range(1-k, k, 2))
    f = [Q(1)]
    for j in shifts:
        f = mul(f, [Q(j), Q(1)])
    s = k // h
    g = [Q(0)] * s + [Q(1)]
    for i in reversed(range(s)):
        exponent = (h-1)*s + i
        g[i] = (f[exponent] - power(g, h)[exponent]) / h
    r = [u-v for u, v in zip(power(g, h), f)]
    while r and not r[-1]:
        r.pop()
    assert r and len(r)-1 < k-s
    return f, g, r


def height_ok(p, eps, x):
    degree = len(p)-1
    return sum(abs(p[i])*x**i for i in range(degree)) <= eps*abs(p[-1])*x**degree


def least_threshold(test):
    hi = 1
    while not test(hi):
        hi *= 2
    lo = hi//2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if test(mid):
            hi = mid
        else:
            lo = mid
    return hi


def height_certificate(k, h, a0, b0):
    assert h>1 and k%h==0 and a0<b0 and gcd(a0,b0)==1
    f, g, r = polynomial_data(k,h)
    eps = Q(1,2)
    while ((1+eps)/(1-eps))**h >= Q(b0,a0):
        eps /= 2
    t = (h-1)*(k//h) - len(r) + 1
    assert t>0
    den = lcm(*(x.denominator for x in g))
    cplus = abs(r[-1])*(1+eps)/(h*(1-eps)**(h-1))
    cminus = abs(r[-1])*(1-eps)/(h*(1+eps)**(h-1))
    assert a0*cplus < b0*cminus
    xbound = least_threshold(lambda x:
                             x**t >= den*b0*cplus and
                             all(height_ok(p,eps,x) for p in (f,g,r)))
    base = k//2+1 if k % 2 else k+1
    step = 1 if k%2 else 2
    first_omitted_n = max(0, (xbound-base+step-1)//step)
    a, b = a0**h, b0**h
    return dict(k=k,h=h,a=a,b=b,epsilon=str(eps),denominator=den,
                remainder_leading=str(r[-1]),remainder_degree=len(r)-1,
                decay_power=t,cminus=str(cminus),cplus=str(cplus),
                first_impossible_center=xbound,first_omitted_n=first_omitted_n)


def certificate(k, h, a0, b0):
    result = height_certificate(k,h,a0,b0)
    a,b = result["a"],result["b"]
    first_omitted_n = result["first_omitted_n"]
    # Run an independent positive integer search on the original interval
    # products, in terms of n,m. Exact product recurrence along each stream.
    # For fixed n there is at most one m because the product is increasing.
    n = m = 0
    pn = pm = prod(range(1,k+1))
    matches = []
    while n < first_omitted_n:
        while a*pm < b*pn:
            pm = pm//(m+1)*(m+k+1)
            m += 1
        if a*pm==b*pn:
            left=lcm(*range(n+1,n+k+1)); right=lcm(*range(m+1,m+k+1))
            assert pn==prod(range(n+1,n+k+1)) and pm==prod(range(m+1,m+k+1))
            matches.append(dict(n=n,m=m,gap=m-n,equal_lcm=(left==right)))
        pn = pn//(n+1)*(n+k+1)
        n += 1
    result["product_equation_solutions"] = matches
    return result


def power_pairs(k,h):
    q = lcm(*range(1,k+1))//k
    # p^e||Q permits p^j in an h-th root only when h*j<=e.
    roots = [1]
    remaining = q
    for p in range(2,k+1):
        exponent = 0
        while remaining % p == 0:
            remaining //= p
            exponent += 1
        if exponent >= h:
            roots = [v*p**j for v in roots for j in range(exponent//h+1)]
    assert remaining == 1
    roots.sort()
    return [(a,b) for a,b in combinations(roots,2)
            if gcd(a,b)==1 and q % ((a*b)**h)==0]


if __name__=='__main__':
    records = []
    for k,h in [(9,3),(10,2),(15,3),(16,2),(18,3)]:
        for a0,b0 in power_pairs(k,h):
            record = certificate(k,h,a0,b0)
            print(record,flush=True)
            records.append(record)
    target = Path(__file__).with_name('runge_power_ratios.json')
    target.write_text(json.dumps(records,indent=2)+'\n')
