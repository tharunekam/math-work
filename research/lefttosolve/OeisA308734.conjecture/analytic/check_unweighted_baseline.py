"""Exact checks of the new non-coprime progression extraction and support bound.
Not a search for Sun representations or a test of Shiu's asymptotic theorem.
"""
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod

LIMIT = 100_000
# Independent signed ordered lattice enumeration of r_2(n).
r = [0] * (LIMIT + 1)
for x in range(isqrt(LIMIT) + 1):
    for y in range(isqrt(LIMIT - x*x) + 1):
        r[x*x+y*y] += (1 if x == 0 else 2) * (1 if y == 0 else 2)
assert all(v % 4 == 0 for v in r[1:])
f = [0] + [v // 4 for v in r[1:]]
# Compare with the divisor-sum formula, including zeros.
divisor = [0] * (LIMIT + 1)
for d in range(1, LIMIT + 1, 2):
    chi = 1 if d % 4 == 1 else -1
    for m in range(d, LIMIT + 1, d):
        divisor[m] += chi
assert divisor == f
print('signed lattice counts versus divisor sum:', LIMIT)

# Check every m in the range at each listed squarefree odd conductor.
# If f(m)>0, all inert p in gcd(m,W) contribute p^2, not just p.
# G is coprime to the surviving modulus Q. The upper bound discards
# congruences at removed primes and at 8; it must not discard any support.
sets = [(3,), (3,5,7), (3,5,7,11,13), (5,13,17,19,23),
        (3,7,11,19,23,31), (3,5,7,11,13,17,19,23,29,31)]
extraction = 0
for ps in sets:
    P = prod(ps)
    W = 8*P
    for m in range(1, LIMIT+1):
        if m % 8 not in (1,2,5):
            continue
        gi = prod(p for p in ps if p % 4 == 3 and m % p == 0)
        ss = [p for p in ps if p % 4 == 1 and m % p == 0]
        gs = prod(ss)
        G, Q = gi*gi*gs, P//(gi*gs)
        assert gcd(G,Q)==1 and W*gi==8*G*Q
        if f[m]:
            assert m % G==0
            t=m//G
            assert gcd(t,Q)==1
            # beta only uses the original class, not the actual integer.
            beta=((m % W)*pow(G,-1,Q)) % Q if Q>1 else 0
            assert t%Q==beta
            assert 0 < f[m] <= (2**len(ss))*f[t]
        elif m % G:
            assert f[m]==0
        extraction += 1
print('non-coprime progression extraction cases:', extraction)

# Independently enumerate the whole modular-circle distribution using
# the convolution of exact square-residue multiplicities. Test the
# numerator of the factored local first moment, not the asymptotic.
local = 0
for ps in [(3,), (5,), (7,), (3,5), (3,7), (3,5,7), (3,7,13)]:
    W=8*prod(ps)
    sq=Counter((x*x)%W for x in range(W))
    counts=[0]*W
    for (a,ca),(b,cb) in product(sq.items(),repeat=2):
        counts[(a+b)%W]+=ca*cb
    for r0 in range(W):
        if r0 % 8 not in (1,2,5):
            continue
        expected=16
        for p in ps:
            expected *= ((2*p-1 if r0%p==0 else p-1) if p%4==1
                         else (1 if r0%p==0 else p+1))
        assert counts[r0]==expected
        local+=1
print('exact factored modular norm counts:', local)

# Check the support interpolation inequality at theta=2 on finite
# residue classes and actual signed norm counts, not on tower searches.
holder=0
for W in (8,24,40,120,168,840,9240):
    for a in range(W):
        if a % 8 not in (1,2,5):
            continue
        values=f[50_000+(a-50_000)%W:LIMIT+1:W]
        assert values
        s1=sum(values)
        s2=sum(v*v for v in values)
        supp=sum(v>0 for v in values)
        assert s1*s1 <= supp*s2
        holder+=1
print('finite progression support interpolation cases:', holder)
