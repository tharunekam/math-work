"""Exhaust actual derivatives in five small-field dimensions and verify the infinite example algebra."""
from collections import Counter
from fractions import Fraction
from math import gcd

def field(m,poly):
    q=1<<m; Q=q*q; M=Q-1
    exp=[];log=[-1]*Q;x=1
    for i in range(M):
        assert log[x]==-1
        exp.append(x);log[x]=i;x<<=1
        if x&Q:x^=poly
    assert x==1
    return exp,log

def test(m,poly):
    q=1<<m;M=q*q-1
    exp,log=field(m,poly)
    divisors=[l for l in range(3,q+2,2) if (q+1)%l==0]
    hits=0; powers=[0]*(M+1)
    for d in range(1,M):
        if gcd(d,M)!=1:continue
        for x in range(1,M+1):powers[x]=exp[log[x]*d%M]
        counts=Counter()
        for x in range(0,M+1,2):
            b=powers[x]^powers[x^1];assert b!=0
            if log[b]%(q+1)==0:counts[b]+=2
        maximum=max(counts.values())
        for L in divisors:
            n=(L-1)//2
            for j in range(m):
                if d%L not in (pow(2,j,L),(-2**j)%L):continue
                k=gcd(2**j-d,q-1)
                collisions=max(0,Fraction(n*n*k,q-1)-n)
                assert sum(counts.values())>=2*q+4*collisions
                assert maximum>=(2*q+4*collisions)/(q-1)
                if maximum<=4:assert k*n*n<=(q-1)*(n+q//2-1)
                hits+=1
    return hits

if __name__=='__main__':
    total=0
    for m,poly in [(2,0x13),(3,0x43),(4,0x11d),(5,0x409),(6,0x1053)]:
        n=test(m,poly);total+=n;print(f'm={m} exhaustive real bins: {n} matching subgroup/Frobenius cases')
    for g in range(11,200,2):
        if g%17==0:continue
        x=1<<g;q=x**4;L=(q+1)//17
        assert gcd(L,17)==1 and gcd(x+1,q-1)==x+1
        for c in range(1,17):
            if c in {pow(2,k,17) for k in range(8)}:continue
            r=x+L*((c-x)*pow(L,-1,17)%17)
            assert r%L==x%L and r%17==c
            assert all(gcd(a,q+1)==1 for a in (r,r+1,r-1,r*r+1))
            assert pow(r,4,L)==L-1
            assert Fraction(2)-Fraction(2,17)+Fraction(9*(x+1),16*17**2)>4
    print(f'{total} local comparisons passed; CRT, height congruences, gcd exclusions and quantitative lower bounds passed')
