"""Enumerate a three-parameter family via projections onto its largest factor w."""
import json
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from math import isqrt, prod
from pathlib import Path
import sys
from pell_fibers import factors, records

@cache
def squarefree(q):
    return prod(p for p,e in factors(q).items() if e%2)

@cache
def fact(q):
    return factors(q)

def search_pair(job):
    u,v,xmax,wmax=job
    marks=defaultdict(dict)
    for x in range(2,xmax+1):
        h=1-x
        k=squarefree(1+x*(u*v-1))
        D=4*u*v*k
        M=(v-u)*(-h)
        ulim=2*u*v*x*wmax+(u+v)*h
        seen=set()
        for U,Y in records(D,M,fact(M),ulim):
            w,rem=divmod(U-(u+v)*h,2*u*v*x)
            if rem or not v<w<=wmax or w in seen: continue
            seen.add(w)
            a,b,c=u*v-1,u*w-1,v*w-1
            cubic=(1+a*x)*(1+b*x)*(1+c*x)
            root=isqrt(cubic)
            assert cubic==root*root
            marks[w][x]=root
    return [(u,v,w,[[1,u*v*w],*[[x,y] for x,y in sorted(xs.items())]]) for w,xs in sorted(marks.items())]

def check_small(u0,u1,gap,xmax,wmax,found):
    check={}
    for u in range(u0,u1+1):
        for v in range(u+1,u+gap+1):
            for w in range(v+1,wmax+1):
                abc=(u*v-1,u*w-1,v*w-1)
                marks=[]
                for x in range(1,xmax+1):
                    f=prod(1+a*x for a in abc);y=isqrt(f)
                    if y*y==f:marks.append([x,y])
                if len(marks)>1:check[(u,v,w)]=marks
    assert check==found

if __name__=='__main__':
    args=list(map(int,sys.argv[1:6]));u0,u1,gap,xmax,wmax=args
    outpath=Path(sys.argv[6]); jobs=[(u,v,xmax,wmax) for u in range(u0,u1+1) for v in range(u+1,u+gap+1)]
    counts=Counter();found={};total=0
    with ProcessPoolExecutor(max_workers=2) as pool,outpath.open('w',buffering=1) as out:
        for batch in pool.map(search_pair,jobs,chunksize=1):
            for u,v,w,xs in batch:
                counts[len(xs)]+=1;total+=1
                print(json.dumps([u,v,w,xs],separators=(',',':')),file=out)
                if wmax<=1000:found[(u,v,w)]=xs
                if len(xs)>=6:print('SIX',u,v,w,xs,flush=True)
    if wmax<=1000:check_small(*args,found)
    print('segmented support count',total,'histogram',dict(sorted(counts.items())),flush=True)
