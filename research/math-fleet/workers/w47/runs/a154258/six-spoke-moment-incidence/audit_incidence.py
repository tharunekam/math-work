"""Exact finite test of the unbounded split-6D two-index incidence bound.
No probabilistic primality or floating-point arithmetic. The analytic proof is independent of this audit.
"""
from math import isqrt
from collections import Counter
from functools import lru_cache

def primes(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for d in range(2,isqrt(n)+1):
        if a[d]:a[d*d::d]=b'\0'*((n-d*d)//d+1)
    return [p for p in range(2,n+1) if a[p]]
@lru_cache(None)
def pf(n):
    a=[];d=2
    while d*d<=n:
        if n%d==0:
            a.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:a.append(n)
    return a
def fibpair(n,p):
    if not n:return 0,1
    a,b=fibpair(n//2,p);c=a*(2*b-a)%p;d=(a*a+b*b)%p
    return (d,(c+d)%p) if n%2 else (c,d)
def period(p):
    t=p-1
    assert fibpair(t,p)==(0,1)
    for d in pf(t):
        while t%d==0 and fibpair(t//d,p)==(0,1):t//=d
    return t

def audit(limit=20000,max_d=257):
    count=grids=pairs=residues=0;max_ratio=(0,1);min_slack=None;lim=None
    for p in primes(limit):
        if p%5 not in (1,4):continue
        T=period(p)
        if T%6:continue
        D=T//6
        if not 7<=D<=max_d or D%2==0:continue
        count+=1
        fs=[];a,b=0,1
        for _ in range(T):fs.append(a);a,b=b,(a+b)%p
        assert (a,b)==(0,1)
        # Independent recurrence produces all states; confirms exact order, not a multiple.
        assert all((fs[i],fs[(i+1)%T])!=(0,1) for i in range(1,T))
        Bs=[[(fs[t]*fs[t])%p for t in range(base,T,6)] for base in (2,4)]
        assert len(set(Bs[0]))==D and set(Bs[0])==set(Bs[1])
        for base in (0,2,4):
            A=fs[base:T:6];assert len(set(A))==D
            for B in Bs:
                C=[0]*p
                for x in A:
                    for y in B:C[(x+y)%p]+=1
                k=(D-5+5)//6;assert max(C)<=D-k
                # Extra finite-moment certificates: for k0<=5, D>=4*k0+3 forces at least k0+1 misses.
                loss=max([k]+[k0+1 for k0 in range(1,6) if D>=4*k0+3])
                assert max(C)<=D-loss
                slack=D-k-max(C)
                if min_slack is None or slack<min_slack:min_slack=slack;lim=(p,D,base,max(C),D-k)
                if max(C)*max_ratio[1]>max_ratio[0]*D:max_ratio=(max(C),D)
                grids+=1;pairs+=D*D;residues+=p
    print('PASS',count,'exact-period primes;',grids,'full grids;',pairs,'pairs;',residues,'all residue counts')
    print('maximum observed fraction',max_ratio,'minimum analytic slack',min_slack,'attained at',lim)
if __name__=='__main__':audit()
