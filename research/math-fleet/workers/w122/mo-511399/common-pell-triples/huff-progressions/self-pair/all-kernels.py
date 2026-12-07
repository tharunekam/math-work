#!/usr/bin/env python3
"""Enumerate positive integer A<B with A B(A+B-1) square."""
import argparse
from collections import defaultdict
from math import gcd, isqrt
from pathlib import Path
from sympy import divisors, factorint, sqrt_mod

def admissible(A, bound):
    f=factorint(A)
    d=1
    for p,e in f.items():
        if e%2: d*=p
    k=A-1
    out=set()
    if d==1:
        for e in divisors(k*k):
            j=k*k//e
            if e>j or (j+e)%2: continue
            U=(j+e)//2
            if (U-k)%2: continue
            B=(U-k)//2
            if A<B<=bound: out.add(B)
        return out
    s=isqrt(d)
    for g in divisors(k):
        m=(k//g)**2
        roots=[0] if m==1 else sqrt_mod(d,m,all_roots=True)
        for r in roots:
            p,q=-r,m
            a0,a1,b0,b1=0,1,1,0
            while True:
                t=(s+p+int(q<0))//q
                a0,a1=a1,t*a1+a0
                b0,b1=b1,t*b1+b0
                if b1>(2*bound+k)//g:break
                U=g*(m*a1+r*b1); V=g*b1
                if U>0 and U*U-d*V*V==k*k and (U-k)%2==0:
                    B=(U-k)//2
                    if A<B<=bound:out.add(B)
                p=t*q-p
                assert (d-p*p)%q==0
                q=(d-p*p)//q
                assert q
    for B in out:
        F=A*B*(A+B-1)
        assert isqrt(F)**2==F
    return out

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--rows',type=int,default=2000)
    cli.add_argument('--digits',type=int,default=100)
    cli.add_argument('--output',default='all-kernels.txt')
    args=cli.parse_args()
    pool=defaultdict(dict); total=0
    for A in range(2,args.rows+1):
        bb=admissible(A,10**args.digits)
        if A<=250:
            brute={B for B in range(A+1,4097) if isqrt(A*B*(A+B-1))**2==A*B*(A+B-1)}
            assert brute=={B for B in bb if B<=4096},(A,brute.symmetric_difference(bb))
        for B in sorted(bb):
            h=gcd(A-1,B-1)
            a,b=(A-1)//h,(B-1)//h
            y=isqrt(A*B*(A+B-1))
            pool[(a,b)][h]=y
        total+=len(bb)
    with open(args.output,'w') as stream:
        for (a,b),marks in sorted(pool.items()):
            print(a,b,*[f'{x}:{y}' for x,y in sorted(marks.items())],file=stream)
    hist=defaultdict(int)
    for row in pool.values():hist[len(row)]+=1
    print('seeds',total,'curves',len(pool),'hist',dict(sorted(hist.items())),flush=True)
