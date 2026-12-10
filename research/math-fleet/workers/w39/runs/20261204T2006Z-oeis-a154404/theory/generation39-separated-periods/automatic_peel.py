"""Exact arithmetic checks for the automatic separated-period peeling theorem."""
from math import gcd, isqrt
from collections import Counter

def fib(n):
    a,b=0,1
    for _ in range(n): a,b=b,a+b
    return a,b

def factors(n):
    out=[];d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:out.append(n)
    return out

def period(p):
    a,b=0,1
    for k in range(1,2*p*p+1):
        a,b=b,(a+b)%p
        if (a,b)==(0,1):return k
    raise AssertionError(p)

def fmod(s,p):
    a,b=0,1
    for _ in range(s):a,b=b,(a+b)%p
    return a

# G(2k)=F_k for even k, L_k for odd k, checked by recurrence.
for k in range(1,401):
    f,g=fib(2*k);a,b=fib(k)
    assert gcd(f,g-1)==(a if k%2==0 else 2*b-a)
print('G(2k) identity regression: 400')
# Sufficient threshold: (2L-1)^(L-1)>4*(13/8)^(D L).
for D,L in [(6,14),(12,178),(24,65536)]:
    assert pow(2*L-1,L-1)*pow(8,D*L)>4*pow(13,D*L)
    print('automatic threshold',D,L)
# All remaining possible extra-prime groups for D=6.
# The exact product of these distinct odd primes exhausts the odd part.
checks=0
for ell,expected in [(5,[11,31]),(7,[29,211]),(11,[199,9901]),(13,[79,521,859])]:
    a,b=fib(3*ell);G=2*b-a;ps=[p for p in factors(G) if p!=2]
    assert ps==expected and all(all(p%d for d in range(2,isqrt(p)+1)) for p in ps)
    assert all(6*ell%period(p)==0 and period(p)%ell==0 for p in ps)
    # Even without the sharper reflection refinement, each nonzero residue
    # has at most two hits in each fixed-m, fixed-mod-6 unit fiber.
    maxcharge=0
    for m in [1,2,3,6]:
        for u in [1,5]:
            lifts=[u+6*j for j in range(ell) if gcd(u+6*j,6*ell)==1]
            assert len(lifts)==ell-1
            cost=0
            for p in ps:
                counts=Counter(fmod(m*v,p) for v in lifts)
                cost+=max((c for x,c in counts.items() if x!=0),default=0)
                assert max((c for x,c in counts.items() if x!=0),default=0)<=2
                checks+=1
            maxcharge=max(maxcharge,cost//len(lifts))
    assert maxcharge<=(1 if ell==5 else 0)
    print('small group',ell,'G',G,'odd primes',ps,'max charged hits',maxcharge)
assert not [p for p in factors(gcd(fib(6)[0],fib(6)[1]-1)) if p!=2]
print('small-group exact fiber checks:',checks)
