"""Replay the bounded incidence filter for candidate representations in PG(3,q).

Checks every integer q <= 143. Fisher's pencil count and the projective
residue obstruction require t > s. The plane-generation and field
representability results exclude STS(13) and STS(15) when k=3.
"""
from collections import defaultdict

def tangent_moments(q, n, k):
    """External points of an (0,1,k)-set in an order-q projective plane."""
    r = (n-1)//(k-1)
    d, e = q+1-r, q*q+q+1-n
    if d < 0 or e < 0:
        return False
    classes = [i for i in range(n%k, n+1, k) if i+(n-i)//k <= q+1]
    if not classes:
        return False
    first = n*d*q
    second = n*(n-1)*d*d+first
    a, b = classes[0], classes[-1]
    return (a*e <= first <= b*e and second+a*b*e <= (a+b)*first and
            all(second+l*h*e >= (l+h)*first for l,h in zip(classes, classes[1:])))

def arithmetic_candidates():
    for k in range(3, 143):
        for s in range(k+2, 145):
            m = 1+s*(k-1)
            if m*s%k or (k == 3 and m in (13,15)):
                continue
            for t in range(s+1,145):
                v, r = k+t*(m-k), 1+t*(s-1)
                if v*r%k or r*t%s or v*(r*t//s)%m:
                    continue
                yield k,s,m,t,v,r

def ambient_counts(q, k, s, m, t, v, r):
    N=q*q+q+1
    if m*s//k+m*(q+1-s) > N or r*t//s+r*(q+1-t) > N:
        return False
    h = v*(r*t//s)//m
    b = v*r//k
    T = b*(q+1-t)
    I = v*N
    return m*h+k*T <= I <= (q+1)*(q*q+1)+(m-1)*h+(k-1)*T

survivors=defaultdict(list)
for k,s,m,t,v,r in arithmetic_candidates():
    for q in range(t-1,144):
        if ambient_counts(q,k,s,m,t,v,r):
            survivors[v,k,m].append(q)
            assert not tangent_moments(q,r,s)

table={case: (min(qs), max(qs), len(qs)) for case,qs in survivors.items()}
assert table == {(307,3,19):(134,143,10),(273,3,21):(121,143,23),(681,6,51):(121,123,3)}
for params, interval in table.items():
    print(params, interval)
print('Every arithmetic survivor for q<=143 violates a projection tangent moment.')
