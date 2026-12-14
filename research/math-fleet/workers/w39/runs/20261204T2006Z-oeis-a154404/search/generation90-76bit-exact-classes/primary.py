#!/usr/bin/env python3
"""G90: exact selected-class census around 2^76, not full interval coverage.
Beam ranks distinct parity-eligible Fibonacci-Catalan shifts by small-prime survival.
Exact residual primality via Sorenson-Webster psi_12 bound (Math Comp 86, 985-1003).
"""
import heapq, math, sys
from collections import Counter
LO=73114651809365617922937
HI=80606443358727023948136
BOUND=318665857834031151167461
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)

def primes(n):
    sieve=bytearray(b'\1')*(n+1); sieve[:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if sieve[p]: sieve[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

def inventory(limit):
    f=[0,1]; c=[1]
    while f[-1]<=limit: f.append(f[-1]+f[-2])
    while c[-1]<=limit:
        t=len(c)-1; c.append(c[-1]*(4*t+2)//(t+2))
    return Counter(f[s]+c[t] for s in range(2,len(f)) for t in range(1,len(c)) if f[s]+c[t]+3<=limit)

def prime(n):
    if n<2: return False
    for p in BASES:
        if n%p==0: return n==p
    assert n<BOUND
    d=n-1; k=0
    while d%2==0: d//=2; k+=1
    for a in BASES:
        x=pow(a,d,n)
        if x==1 or x==n-1: continue
        for _ in range(k-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def masks(h,q):
    m=[0]*q
    for i,x in enumerate(h): m[x%q] |= 1<<i
    return m

def main():
    width=int(sys.argv[1]); keep=int(sys.argv[2]); out=sys.argv[3]
    assert 0<keep<=width and HI<BOUND
    weights=inventory(HI)
    assert weights==inventory(LO)
    # A residual equal to a screening prime must not be discarded.
    # Separate the near-boundary shifts globally and enumerate them without the wheel.
    h=sorted(weights); safe=[x for x in h if LO-x>1021]; edge=[x for x in h if LO-x<=1021]
    ps=primes(1021); wheel=[p for p in ps if 2<p<=59]; extra=[p for p in ps if p>59]
    m={p:masks(safe,p) for p in ps}; full=(1<<len(safe))-1
    targets={}; M=2
    for parity in (0,1):
        states=[((full ^ m[2][parity]).bit_count(),parity,full ^ m[2][parity])]; M=2
        for q in wheel:
            inv=pow(M,-1,q); newM=M*q
            def children():
                for _,r,S in states:
                    for b in range(q):
                        rr=r+M*((b-r)*inv%q)
                        first=LO+(rr-LO)%newM
                        if first<=HI:
                            T=S & ~m[q][b]
                            yield T.bit_count(),rr,T
            states=heapq.nsmallest(width,children()); M=newM
        chosen=states[:keep]
        for _,r,S in chosen:
            for n in range(LO+(r-LO)%M,HI+1,M):
                assert n not in targets
                targets[n]=S
        print('parity',parity,'classes',len(chosen),'best_wheel',chosen[0][0],'worst_wheel',chosen[-1][0],flush=True)
    print("targets",len(targets),"modulus",M,flush=True)
    after=int(sys.argv[4]) if len(sys.argv)>4 else 0
    through=int(sys.argv[5]) if len(sys.argv)>5 else HI
    counts=Counter(); tests=0; sum_dist=0; sum_idx=0; minimum=None; mins=[]
    with open(out,'w') as fp:
        for n,S in sorted(targets.items()):
            if n<=after or n>through: continue
            for q in extra: S &= ~m[q][n%q]
            wins=[]
            while S:
                bit=S & -S; S-=bit; h0=safe[bit.bit_length()-1]; tests+=1
                if prime(n-h0): wins.append(h0)
            for h0 in edge:
                if n-h0>=3 and (n-h0)%2:
                    tests+=1
                    if prime(n-h0): wins.append(h0)
            wins.sort(); distinct=len(wins); indexed=sum(weights[x] for x in wins)
            counts[indexed]+=1; sum_dist+=distinct; sum_idx+=indexed
            if minimum is None or indexed<minimum: minimum=indexed; mins=[n]
            elif indexed==minimum: mins.append(n)
            print(n,distinct,indexed,','.join(map(str,wins)),sep='\t',file=fp)
    print('summary',LO,HI,M,len(targets),len(h),sum(weights.values()),len(edge),tests,sum_dist,sum_idx,minimum,','.join(map(str,mins)))
    print('hist',sorted(counts.items()))

if __name__=='__main__': main()
