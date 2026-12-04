"""Exact free branch loci for the rank-one weighted family at maximum norm 64."""
from itertools import combinations
from collections import Counter

def norm(z):
    a, b = z
    return a*a-a*b+b*b

def multiply(z, w):
    a, b = z
    x, y = w
    return a*x-b*y, a*y+b*x-b*y

def divides(z, w):
    # w/z = w * conjugate(z) / norm(z)
    a, b = z
    numerator = multiply(w, (a-b, -b))
    return all(t % norm(z) == 0 for t in numerator)

def bound(p, n):
    return (p-n)**2 if n < 0 else n*n+n*p+p*p

def kernels(p, n):
    return ((n-p, 0), (n, -p), (n+p, p))

# One generator per nonzero Eisenstein ideal in the norm bound.  Choose the
# unique associate in the half-open 60-degree sector from 1 to 1+omega.
ideals = sorted(((a,b) for a in range(1,20) for b in range(a)
                 if norm((a,b)) <= 64), key=lambda z:(norm(z),z))

phi = {}
for d in ideals:
    phi[d] = norm(d) - sum(v for e,v in phi.items() if divides(e,d))
assert phi[(1,0)] == 1
assert all(v > 0 for v in phi.values())

def free_locus(p, n):
    return {d for d in ideals if not divides(d,(p,-p)) and
            any(divides(d,z) for z in kernels(p,n))}
def branch_count(s, t):
    a = sum(phi[d] for d in s ^ t)
    assert a%3==0
    return a//3

stats = Counter()
examples, pairs = [], []
for p in range(1, 9):
    ns = [n for n in range(-8,9) if n not in (0,p) and bound(p,n) <= 64]
    loci = {n:free_locus(p,n) for n in ns}
    for n,s in loci.items():
        from math import gcd
        k=gcd(p,n)
        delta=3 if (n-p)//k%3==0 else 1
        assert sum(phi[d] for d in s)//3 == n**2+p**2-delta*k*k
    for n,m in combinations(ns,2):
        r=branch_count(loci[n],loci[m])
        if r<3:pairs.append((p,n,m,r))
    for triple in combinations(ns,3):
        r = max(branch_count(loci[n],loci[m]) for n,m in combinations(triple,2))
        stats[r]+=1; examples.append((r,p,triple))
print('Covered quadruples',sum(stats.values()))
print('Minimum maximum branch count',min(stats))
print('Minimizers',[(p,t) for r,p,t in examples if r==min(stats)])
print('Small pair counts below 3',pairs)
print('Certified triples by lower bound',sorted(stats.items()))
assert min(stats)>=3
