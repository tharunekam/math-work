"""For fixed a,b, enumerate c by quadratic progressions for each positive input."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt,prod
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse,json
from sympy import sqrt_mod

@lru_cache(maxsize=65536)
def roots(k,n):
    if n==1: return (0,)
    return tuple(int(z) for z in sqrt_mod(pow(k,-1,n),n,all_roots=True))

def kernels(top):
    ds=list(range(top+1))
    for p in range(2,isqrt(top)+1):
        if ds[p]==p:
            for j in range(p*p,top+1,p):
                if ds[j]==j: ds[j]=p
    ks=[1]*(top+1)
    for i in range(2,top+1):
        p=ds[i]; q=i//p
        ks[i]=ks[q//p] if q%p==0 else p*ks[q]
    return ks

def one(a,b,nmax,clo,chi,audit=False):
    know=kernels(b*nmax+1); found={}
    for n in range(1,nmax+1):
        i,j=know[a*n+1],know[b*n+1];k=(i*j)//gcd(i,j)**2
        hi=isqrt((n*chi+1)//k)
        lo=isqrt((n*clo)//k)+1
        for z in roots(k%n,n):
            start=lo+(z-lo)%n
            for u in range(start,hi+1,n):
                c=(k*u*u-1)//n
                assert clo<=c<=chi
                if c in found:
                    previous=found[c]
                    if isinstance(previous,int): found[c]=[previous,n]
                    else: previous.append(n)
                else: found[c]=n
    rich={c:v for c,v in found.items() if isinstance(v,list) and len(v)>=3}
    if audit:
        direct={}
        for c in range(clo,chi+1):
            vals=[]
            for n in range(1,nmax+1):
                t=(a*n+1)*(b*n+1)*(c*n+1)
                if isqrt(t)**2==t: vals.append(n)
            if len(vals)>=3: direct[c]=vals
        assert direct==rich
    for c,ns in rich.items():
        assert all(isqrt((a*n+1)*(b*n+1)*(c*n+1))**2==(a*n+1)*(b*n+1)*(c*n+1) for n in ns)
    return {'a':a,'b':b,'hist':dict(Counter(1 if isinstance(ns,int) else len(ns) for ns in found.values())),'rich':sorted(rich.items())}

def worker(args):return one(*args)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('amin','amax','bmax','inputs','clo','chi'):p.add_argument(k,type=int)
    p.add_argument('output',type=Path);p.add_argument('--audit',action='store_true')
    t=p.parse_args()
    prev={tuple([r['a'],r['b']]) for r in map(json.loads,t.output.read_text().splitlines())} if t.output.exists() else set()
    tasks=((a,b,t.inputs,max(t.clo,b+1),t.chi,t.audit) for a in range(t.amin,t.amax+1) for b in range(a+1,t.bmax+1) if (a,b) not in prev)
    with ProcessPoolExecutor(max_workers=3) as pool,t.output.open('a',buffering=1) as out:
        for r in pool.map(worker,tasks,chunksize=2):
            out.write(json.dumps(r,separators=(',',':'))+'\n')
            for c,m in r['rich']:
                if len(m)>=5: print('rich',r['a'],r['b'],c,m,flush=True)
