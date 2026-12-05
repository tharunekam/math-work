"""Exact small-input scans on positive specializations of the newly classified rows."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
import json
from math import isqrt,prod
from pathlib import Path

primes=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71)

@lru_cache(maxsize=None)
def masks(p,k,H):
    qr={r*r%p for r in range(1,p)}
    nonres=zero=0
    for j in range(p):
        v=(1+k*(j+1))%p
        if not v:zero|=1<<j
        elif v not in qr:nonres|=1<<j
    repeat=((1<<(p*((H+p-1)//p)))-1)//((1<<p)-1)
    keep=(1<<H)-1
    return (nonres*repeat)&keep,(zero*repeat)&keep

def block(job):
    k,l,m,n,T,H=job
    rows=[];counts=Counter();checks=0
    for t in range(1,T+1):
        b=k*t+l;c=1+(t+1)*b
        marks={t,m*t+n}
        bits=(1<<H)-1
        for x in marks:
            if x<=H:bits&=~(1<<(x-1))
        for p in primes:
            s,z=masks(p,1,H);r,y=masks(p,b%p,H);u,v=masks(p,c%p,H)
            bits&=~((s^r^u)&~(z|y|v))
            if not bits:break
        while bits:
            q=bits&-bits;bits^=q;x=q.bit_length();checks+=1
            val=(1+x)*(1+b*x)*(1+c*x)
            if isqrt(val)**2==val:marks.add(x)
        counts[len(marks)]+=1
        if len(marks)>=3:
            root=[]
            for x in sorted(marks):
                val=(1+x)*(1+b*x)*(1+c*x);y=isqrt(val);assert y*y==val
                root.append([x,y])
            rows.append([[1,b,c],root,t])
            if len(root)>=6:print('SIX',b,c,root,flush=True)
    return {'coefficients':[k,l,m,n],'parameters':T,'input_limit':H,'histogram':counts,'checks':checks,'more':rows}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('max_s',type=int);ap.add_argument('max_t',type=int)
    ap.add_argument('max_x',type=int);ap.add_argument('out',type=Path)
    a=ap.parse_args()
    C=[(18,11,9,4)]+[(4*s*s,4*(s*s-e*s+1),s*s,s*s-e*s)
                       for s in range(1,a.max_s+1) for e in (-1,1) if (s,e)!=(1,1)]
    total=Counter();checks=0
    with ProcessPoolExecutor(max_workers=2) as pool,gzip.open(a.out,'wt') as f:
        for row in pool.map(block,((k,l,m,n,a.max_t,a.max_x) for k,l,m,n in C)):
            print(json.dumps(row,separators=(',',':')),file=f)
            total.update(row['histogram']);checks+=row['checks']
    print(json.dumps({'affine_families':len(C),'models':sum(total.values()),
                      'histogram':total,'direct_survivor_checks':checks},sort_keys=True))
