"""Remove impossible isolated squareclasses by necessary conditions at prime powers before exact CF."""
from functools import lru_cache
from itertools import combinations
from math import isqrt,prod
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import hashlib,json,sys
from project import D,BOUND,factor_one
from follow import root_count
from pell_fibers import records,squarefree_choices

@lru_cache(maxsize=256)
def square_residues(m):return {i*i%m for i in range(m)}

def filter_class(a,b,c,ds):
    before=len(ds)
    # For odd p | b-a with a not 0 mod p, if d is a nonsquare mod p then
    # the first two factors must both vanish. At that unique x, test the third.
    for p in factor_one(b-a):
        if p==2:continue
        leg=lambda v:pow(v%p,(p-1)//2,p)
        if a%p==0 or leg(a*(a-c))==1:
            ds=[d for d in ds if leg(d)!=p-1]
    mods=[256,81,25]
    bad=set().union(*(factor_one(n) for n in [a,b,c,abs(a-b),abs(a-c),abs(b-c)]))
    mods.extend(p*p if p<=19 else p for p in sorted(bad) if 7<=p<=127)
    for m in mods:
        pairs={(1+c*x)%m<<16|((1+a*x)*(1+b*x))%m for x in range(m)}
        classes={d%m for d in ds};admitted=set()
        for e in classes:
            target={e*y%m for y in square_residues(m)}
            if any((z>>16) in target and (z&65535) in target for z in pairs):
                admitted.add(e)
        ds=[d for d in ds if d%m in admitted]
    return ds,before

def plans(abc):
    out=[]
    for c in abc:
        a,b=[s for s in abc if s!=c];assert a<b
        fc=factor_one(c);kf=factor_one(b-a)
        support=dict(Counter(factor_one(abs(c-a)))+Counter(factor_one(abs(c-b))))
        ds=[d for d in squarefree_choices(support) if all((p==2 and d%2) or (p>2 and pow(d,(p-1)//2,p)==1) for p in fc)]
        ds,old=filter_class(a,b,c,ds)
        counts=[prod(1+sum(root_count(a*b*d,p,2*i) for i in range(1,e+1)) for p,e in kf.items()) for d in ds]
        out.append((sum(counts),a,b,c,kf,ds,old))
    return min(out,key=lambda p:p[0])

def solve(abc):
    n,a,b,c,kf,ds,old=plans(abc)
    marks={};counts=[]
    for d in ds:
        k=0
        for U,V in records(a*b*d,b-a,kf,2*a*b*BOUND+a+b):
            k+=1;x,rem=divmod(U-a-b,2*a*b)
            if rem or not 1<=x<=BOUND:continue
            z,r=divmod(1+c*x,d)
            if r or isqrt(z)**2!=z:continue
            v=prod(1+s*x for s in abc);y=isqrt(v)
            assert y*y==v;marks[x]=y
        counts.append(k)
    return dict(abc=abc,status='completed',bound=str(BOUND),base=[a,b,c],preClasses=old,classCount=len(ds),classSHA256=hashlib.sha256(json.dumps(ds,separators=(',',':')).encode()).hexdigest(),estimatedStreams=n,norms=sum(counts),marks=sorted(marks.items()))

if __name__=='__main__':
    raw=[r['abc'] for r in map(json.loads,(D/'first-pell.jsonl').read_bytes().splitlines()) if r['status']=='budget_skipped']
    p=D/'refined-pell.jsonl'
    exists={tuple(r['abc']) for r in map(json.loads,p.read_bytes().splitlines())} if p.exists() else set()
    todo=[a for a in raw if tuple(a) not in exists]
    with ProcessPoolExecutor(3) as pool,p.open('a') as f:
        for z in pool.map(solve,todo,chunksize=1):
            print(json.dumps(z,separators=(',',':')),file=f,flush=True)
            if len(z['marks'])>=4:print(z['abc'],z['marks'],flush=True)
