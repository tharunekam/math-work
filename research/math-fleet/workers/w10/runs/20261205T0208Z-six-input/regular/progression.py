"""Regular models c=a+b+abq with independently marked inputs in a prescribed interval."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path
import argparse,json,sys
from sympy import sqrt_mod
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'incidence'))
from incidence import kernels

@lru_cache(maxsize=16384)
def residues(k,m):
    return [0] if m==1 else [int(t) for t in sqrt_mod(k,m,all_roots=True)]

def run(row):
    a,b,xlo,xhi,lo,hi,audit=row
    ks=kernels(b*xhi+1)
    once=set(); repeated={}
    for x in range(xlo,xhi+1):
        k1,k2=ks[a*x+1],ks[b*x+1];k=k1*k2//gcd(k1,k2)**2
        K=a*b*x; C=1+(a+b)*x; g=gcd(k,K)
        if C%g:continue
        m=K//g; residue=0 if m==1 else (C//g)*pow(k//g,-1,m)%m
        lower=isqrt(x*lo//k)+1;upper=isqrt((x*hi+1)//k)
        for s in residues(residue,m):
            for u in range(lower+(s-lower)%m,upper+1,m):
                c=(k*u*u-1)//x;q=(c-a-b)//(a*b)
                assert a+b+a*b*q==c and q>0
                if q==x:continue
                if c in once: repeated[c]=repeated.get(c,1)+1
                else: once.add(c)
    result=[]
    for c,count in sorted(repeated.items()):
        q=(c-a-b)//(a*b)
        marks=[x for x in range(xlo,xhi+1) if x!=q and isqr((a*x+1)*(b*x+1)*(c*x+1))]
        assert count==len(marks) and isqr((a*q+1)*(b*q+1)*(c*q+1))
        result.append([c,q,marks])
    if audit:
        expected=[]
        for c in range(lo+(a+b-lo)%(a*b),hi+1,a*b):
            q=(c-a-b)//(a*b)
            if q<=0:continue
            marks=[x for x in range(xlo,xhi+1) if x!=q and isqr((a*x+1)*(b*x+1)*(c*x+1))]
            if len(marks)>=2:expected.append([c,q,marks])
        assert result==expected
    return dict(a=a,b=b,once_or_more=len(once),repeated=result)

def isqr(n):return isqrt(n)**2==n

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('amin','amax','bmax','xlo','xhi','lo','hi'):p.add_argument(k,type=int)
    p.add_argument('output',type=Path);p.add_argument('--audit',action='store_true')
    t=p.parse_args();seen=set()
    if t.output.exists():seen={(j['a'],j['b']) for j in map(json.loads,t.output.read_text().splitlines())}
    configs=((a,b,t.xlo,t.xhi,t.lo,t.hi,t.audit) for a in range(t.amin,t.amax+1) for b in range(a+1,t.bmax+1) if (a,b) not in seen)
    with ProcessPoolExecutor(max_workers=3) as pool,t.output.open('a',buffering=1) as f:
        for r in pool.map(run,configs,chunksize=1):
            f.write(json.dumps(r,separators=(',',':'))+'\n')
            for c,q,x in r['repeated']:
                if len(x)>=4: print('rich',r['a'],r['b'],c,x,q,flush=True)
