"""A bounded generalized Pell search with an integral nonunit scaling at a witnessed input."""
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import isqrt,prod
from pathlib import Path
import json,sys
from pell_fibers import records,factors

@lru_cache(maxsize=65536)
def fact(n):return factors(n)

def divisors(n):
    out=[1]
    for p,e in fact(n).items():out=[w*p**j for w in out for j in range(e+1)]
    return out

def pair(args):
    Q,t,a,xmax,bmax=args;d=(Q*Q-1)//t;n=Q*Q*(1+a*t);found=defaultdict(dict)
    for x in range(1,xmax+1):
        if x==t:continue
        A=1+a*x;k=prod(p for p,e in fact(A).items() if e%2)
        m=1+(Q*Q*a+d)*x;K=abs(m-n)
        if K==0: raise ValueError('proportional factors outside the stated parameter bounds')
        for U,Y in records(4*n*k,K,fact(K),2*n*x*bmax+m+n):
            b,rem=divmod(U-m-n,2*n*x)
            if rem or not a<b<=bmax:continue
            c=Q*Q*(a+b+a*b*t)+d;abc=(a,b,c)
            val=prod(1+j*x for j in abc);y=isqrt(val);assert val==y*y
            found[abc][x]=y;found[abc][t]=Q*(1+a*t)*(1+b*t)
    if bmax<=1000:
        direct={}
        for b in range(a+1,bmax+1):
            c=Q*Q*(a+b+a*b*t)+d;abc=(a,b,c);hits={}
            for x in range(1,xmax+1):
                if x==t:continue
                val=prod(1+j*x for j in abc);y=isqrt(val)
                if y*y==val:hits[x]=y
            if hits: hits[t]=Q*(1+a*t)*(1+b*t); direct[abc]=hits
        assert direct==found,(Q,t,a)
    return found

def main(qmax,amax,xmax,bmax,out):
    totals=defaultdict(dict);jobs=[(q,t,a,xmax,bmax) for q in range(2,qmax+1) for t in divisors(q*q-1) for a in range(1,amax+1)]
    with ProcessPoolExecutor(max_workers=2) as pool:
        for found in pool.map(pair,jobs,chunksize=1):
            for abc,vals in found.items():totals[abc].update(vals)
    hist=Counter();allmodels=0
    with Path(out).open('w') as fp:
        for abc,marks in sorted(totals.items()):
            assert all(prod(1+a*x for a in abc)==y*y for x,y in marks.items());hs=sorted(marks.items());hist[len(hs)]+=1;allmodels+=1
            if len(hs)>=3:print(json.dumps([abc,None,hs],separators=(',',':')),file=fp)
            if len(hs)>=6:print('SIX',abc,hs,flush=True)
    print(qmax,amax,xmax,bmax,'jobs',len(jobs),'models',allmodels,'counts',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:5]),sys.argv[5])
