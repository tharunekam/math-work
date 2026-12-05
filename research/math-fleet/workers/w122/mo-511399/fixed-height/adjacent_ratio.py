"""Exact two-mark construction in adjacent rational normalization components."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import isqrt, prod
from pathlib import Path
import json,sys
from pell_fibers import records, factors

def block(job):
    p,s,limit,bound=job
    k=prod(f for f,e in factors(s).items() if e%2)
    A=(p+1)**2*((2*p+1)*s-2);B=2*((p+2)-s*(p+1)**2);t=2*p+1
    candidates=set();found=[]
    for U,V in records(4*A*k,abs(B),factors(abs(B)),2*A*limit+B):
        r,rem=divmod(U-B,2*A)
        if rem or not s<r<=limit:continue
        candidates.add(r)
    if limit<=500:
        brute={r for r in range(s+1,limit+1) if isqrt(s*r*(A*r+B))**2==s*r*(A*r+B)}
        assert candidates==brute,(p,s,candidates,brute)
    for r in sorted(candidates):
        a=s*p-1;b=r*p-1;c=A*r+B-1
        assert 0<a<b<c and p*p*c==(p+1)**2*(a+b+a*b*t)+1
        marks={}
        for x in [1,t]:
            v=(1+a*x)*(1+b*x)*(1+c*x);y=isqrt(v);assert y*y==v;marks[x]=y
        for x in range(2,bound+1):
            if x==t:continue
            v=(1+a*x)*(1+b*x)*(1+c*x);y=isqrt(v)
            if y*y==v:marks[x]=y
        found.append(([a,b,c],t,sorted(marks.items())))
    return found

def scan(pmax,smax,rmax,xmax,out):
    jobs=[(p,s,rmax,xmax) for p in range(7,pmax+1) for s in range(1,smax+1)];counts=Counter();unique=set()
    with ProcessPoolExecutor(max_workers=2) as pool,Path(out).open('w') as fp:
        for batch in pool.map(block,jobs,chunksize=2):
            for abc,t,marks in batch:
                assert tuple(abc) not in unique;unique.add(tuple(abc));counts[len(marks)]+=1
                print(json.dumps([abc,t,marks],separators=(',',':')),file=fp)
                if len(marks)>=6:print('SIX',abc,marks,flush=True)
    print('p,s,r,x',pmax,smax,rmax,xmax,'jobs',len(jobs),'histogram',dict(counts),flush=True)
if __name__=='__main__':scan(*map(int,sys.argv[1:5]),sys.argv[5])
