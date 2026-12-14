#!/usr/bin/env python3
"""Independent full indexed enumeration; no primary beam, masks, or MR routine.
Audit all selected class lifts using binomial Catalans, fast doubling Fibonacci,
product-GCD presieve and SymPy's strong probable-prime implementation with the
proven Sorenson-Webster 13-prime bound. Output same exact witness-shift list.
"""
from collections import Counter
from math import comb, gcd, prod
from pathlib import Path
import sys
from sympy import primerange
from sympy.ntheory.primetest import mr
LO=73114651809365617922937
HI=80606443358727023948136
M=1922760350154212639070
BOUND=3317044064679887385961981
BASES=list(primerange(2,42))
assert len(BASES)==13 and HI<BOUND
PS=list(primerange(2,1022)); W=prod(PS)

def fib(n):
    if n==0: return (0,1)
    a,b=fib(n//2); c=a*(2*b-a); d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)

def inventory(n):
    f=[]; s=2
    while (v:=fib(s)[0])<=n: f.append(v); s+=1
    c=[]; t=1
    while (v:=comb(2*t,t)//(t+1))<=n: c.append(v); t+=1
    return Counter(x+y for x in f for y in c if x+y<=n-3)

def main():
    a,b=int(sys.argv[2]),int(sys.argv[3]); out=sys.argv[4]
    nums=[int(l.split('\t')[0]) for l in Path(sys.argv[1]).read_text().splitlines()]
    assert nums==sorted(set(nums)) and all(LO<=n<=HI for n in nums)
    classes={n%M for n in nums}; assert len(classes)==1024
    assert Counter(r%2 for r in classes)=={0:512,1:512}
    assert nums==sorted(n for r in classes for n in range(LO+(r-LO)%M,HI+1,M))
    w=inventory(LO); assert w==inventory(HI)
    shifts={parity:[h for h in sorted(w) if h%2!=parity] for parity in (0,1)}
    tested=0; total=0; md=None; chunk=nums[a:b]
    with open(out,'w') as fp:
        for n in chunk:
            hits=[]
            for h in shifts[n%2]:
                p=n-h
                if p<3: continue
                if p<=1021:
                    prime=p in PS
                elif gcd(p,W)!=1: continue
                else:
                    tested+=1; prime=mr(p,BASES)
                if prime: hits.append(h)
            count=sum(w[h] for h in hits); total+=count
            md=count if md is None else min(md,count)
            print(n,len(hits),count,','.join(map(str,hits)),sep='\t',file=fp)
    print('audit',a,b,len(chunk),len(w),sum(w.values()),tested,total,md)
if __name__=='__main__': main()
