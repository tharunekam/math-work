"""Search the remaining low-height rational normalizations at a known marked input."""
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
from pell_fibers import records, factors

@lru_cache(maxsize=65536)
def fac(n): return factors(n)

def divisors(n):
    ds=[1]
    for p,e in fac(n).items():ds=[a*p**j for a in ds for j in range(e+1)]
    return ds

def coefficient(P,Q,a,b,t,d):
    c,rem=divmod(Q*Q*(a+b+a*b*t)+d,P*P)
    return c if rem==0 and c>0 and c not in (a,b) else None

def block(job):
    P,Q,a,t,xmax,bmax=job;h=Q*Q-P*P;d=h//t;n=Q*Q*(1+a*t);found=defaultdict(dict);linear=Q*Q*a+d
    if not linear:return {}
    for x in range(1,xmax+1):
        if x==t:continue
        m=P*P+linear*x;k=prod(p for p,e in fac(1+a*x).items() if e%2);K=abs(m-n);assert K>0
        ulim=2*n*x*bmax+m+n
        if ulim<=K:continue
        for U,Y in records(4*n*k,K,fac(K),ulim):
            b,rem=divmod(U-m-n,2*n*x)
            if rem or not a<b<=bmax:continue
            c=coefficient(P,Q,a,b,t,d)
            if c is None:continue
            abc=tuple(sorted((a,b,c)));v=prod(1+j*x for j in abc);y=isqrt(v);assert y*y==v
            ordinate,rem=divmod(Q*(1+a*t)*(1+b*t),P);assert not rem and ordinate*ordinate==prod(1+j*t for j in abc)
            found[abc][x]=y;found[abc][t]=ordinate
    if bmax<=300:
        direct={}
        for b in range(a+1,bmax+1):
            c=coefficient(P,Q,a,b,t,d)
            if c is None:continue
            abc=tuple(sorted((a,b,c)));marks={}
            for x in range(1,xmax+1):
                if x==t:continue
                v=prod(1+j*x for j in abc);y=isqrt(v)
                if y*y==v:marks[x]=y
            if marks:marks[t]=isqrt(prod(1+j*t for j in abc));direct[abc]=marks
        assert direct==found,(P,Q,t,a)
    return found

def run(pmax,qmax,amax,xmax,bmax,out):
    jobs=[(P,Q,a,t,xmax,bmax) for P in range(2,pmax+1) for Q in range(1,qmax+1) if gcd(P,Q)==1 for t in divisors(abs(P*P-Q*Q)) for a in range(1,amax+1)];allmarks=defaultdict(dict)
    with ProcessPoolExecutor(max_workers=2) as pool:
        for marks in pool.map(block,jobs,chunksize=2):
            for abc,xs in marks.items():allmarks[abc].update(xs)
    hist=Counter()
    with Path(out).open('w') as dest:
        for abc,xs in sorted(allmarks.items()):
            hist[len(xs)]+=1
            if len(xs)>=3:print(json.dumps([abc,None,sorted(xs.items())],separators=(',',':')),file=dest)
            if len(xs)>=6:print('SIX',abc,sorted(xs.items()),flush=True)
    print('P,Q,a,x,b',pmax,qmax,amax,xmax,bmax,'jobs',len(jobs),'models',len(allmarks),'histogram',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:6]),sys.argv[6])
