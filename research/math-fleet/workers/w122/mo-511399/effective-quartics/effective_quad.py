"""Enumerate fixed-height coincidences for all coefficients when the quartic has square leading term."""
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
from pell_fibers import factors,records

@lru_cache(maxsize=20000)
def sf(n):return prod(p for p,e in factors(n).items() if e%2)
@lru_cache(maxsize=20000)
def known_factors(n):return factors(n)

def linear_convolution(a,b):
    values=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):values[i+j]+=x*y
    return values

def quadratic(a,t,m,n,x):
    M=n*t+(m-n)*x;N=m*t
    return [v*(1+a*x) for v in linear_convolution((1,x),(M,N*x))]

def model(a,t,m,n,b):
    c,rem=divmod(m*t*b+m-n,n*t)
    return tuple(sorted((a,b,c))) if rem==0 and c>0 and len({a,b,c})==3 else None

def marks(abc,xs):
    if not abc:return None
    answer={}
    for x in xs:
        val=prod(1+j*x for j in abc);y=isqrt(val)
        if y*y!=val:return None
        answer[x]=y
    return answer

def coefficient_cutoff(poly):
    e,d,c,b,a=poly;s=isqrt(a);assert s*s==a and s>0
    h2=8*s**4;h1=4*s*s*b;h0=4*s*s*c-b*b
    r1=64*s**6*d-2*h0*h1;r0=64*s**6*e-h0*h0
    assert 64*s**6*c==h1*h1+2*h0*h2 and 64*s**6*b==2*h1*h2
    assert r0 or r1
    limit=2+max((2*(abs(h1)+abs(h0)))//h2,(abs(r1)+abs(r0)+1)//h2)
    exceptional=[]
    if r1:
        q,rem=divmod(-r0,r1)
        if rem==0 and q>limit:exceptional.append(q)
    return limit,exceptional

def pencil(job):
    a,t,P,Q,xmax,control=job;n=P*P;m=Q*Q*(1+a*t);counts=Counter();found=defaultdict(dict);biggest=0
    if n==m:return counts,found,biggest
    impossible = (m-n)%t != 0 or ((m-n)//t)%gcd(m,n) != 0
    if impossible:counts['empty_pencils']+=1
    groups=defaultdict(list)
    for u in range(1,xmax+1):
        if u!=t:groups[sf(1+a*u)].append(u)
    for xs in groups.values():
        for u,v in combinations(xs,2):
            if n*(v-t)*u==m*(u-t)*v or n*(u-t)*v==m*(v-t)*u:counts['overlap']+=1;continue
            counts['quartics']+=1
            if impossible:counts['empty_by_integrality']+=1;continue
            quartic=linear_convolution(quadratic(a,t,m,n,u),quadratic(a,t,m,n,v));limit,extra=coefficient_cutoff(quartic);biggest=max(biggest,limit)
            M=n*t+(m-n)*u;N=m*t;k=sf(n*t*(1+a*u));K=abs(M-N);assert K>0
            candidates=set(extra);upper=2*N*u*limit+M+N
            if upper>K:
                for U,Y in records(4*N*k,K,known_factors(K),upper):
                    b,rem=divmod(U-M-N,2*N*u)
                    if rem==0 and 1<=b<=limit:candidates.add(b)
            hits={}
            for b in candidates:
                abc=model(a,t,m,n,b);w=marks(abc,(t,u,v))
                if w:hits[b]=w;found[abc].update(w)
            counts['incidences']+=len(hits)
            if control:
                direct={b:w for b in range(1,control+1) if (w:=marks(model(a,t,m,n,b),(t,u,v)))}
                assert direct=={b:w for b,w in hits.items() if b<=control},(job,u,v,direct,hits)
    return counts,found,biggest

def run(amax,tmax,pmax,qmax,xmax,control,out):
    jobs=[(a,t,p,q,xmax,control) for a in range(1,amax+1) for t in range(1,tmax+1) for p in range(1,pmax+1) for q in range(1,qmax+1) if gcd(p,q)==1];counts=Counter();found=defaultdict(dict);biggest=0
    with ProcessPoolExecutor(max_workers=2) as pool:
        for part,models,b in pool.map(pencil,jobs,chunksize=1):
            counts.update(part);biggest=max(biggest,b)
            for abc,w in models.items():found[abc].update(w)
    hist=Counter();maxb=0
    with Path(out).open('w') as f:
        for abc,w in sorted(found.items()):
            hist[len(w)]+=1;maxb=max(maxb,max(abc));print(json.dumps([abc,None,sorted(w.items())],separators=(',',':')),file=f)
            if len(w)>=6:print('SIX',abc,w,flush=True)
    print('boxes',amax,tmax,pmax,qmax,xmax,control,'jobs',len(jobs),'quartics',dict(counts),'maximum proved bound',biggest,'largest recovered coefficient',maxb,'histogram',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:7]),sys.argv[7])
