"""Exact scale-uniform conditional top-block comparisons when convex order is inconclusive."""
from fractions import Fraction as F
from math import comb,gcd
from functools import lru_cache
import json,sys,time

@lru_cache(maxsize=1500)
def row(a):
    out=[1]
    for p in range(1,a+1):out.append(out[-1]*(a-p+1)//p)
    return out

@lru_cache(maxsize=5)
def left(g,c,n0):
    out=[0]*(c*n0+1)
    for i in range(c+1):
        w=comb(c,i)*(g-1)**i
        for p,v in enumerate(row(n0*i)):out[p]+=w*v
    return out

def atom_puts(g,c,j):
    mu=F(c,g);p=F(j,g)
    weights=[F(comb(c,i)*(g-1)**(c-i),g**c) for i in range(c+1)]
    for k in range(max(0,int(mu-2)),min(c,int(mu+2)+1)+1):
        x=sum((k-i)*w for i,w in enumerate(weights[:k]))
        y=(1-p)*max(k-mu+2*p,0)+p*max(k-mu-2*(1-p),0)
        if x<y:return False
    return True

def audit(g):
    printrows=[];start=time.monotonic()
    for c in range(2*g-2,2*g+4):
        failures=[];need=0
        for j in range(1,g):
            if atom_puts(g,c,j):continue
            need+=1
            n0=g//gcd(c-2*j,g)
            E=n0*c;l=n0*(c-2*j)//g
            donor=left(g,c,n0);high=row(E-l);low=row(E-l-2*n0)
            for p,z in enumerate(donor):
                R=(g-j)*(high[p] if p<len(high) else 0)+j*(low[p] if p<len(low) else 0)
                if z<g**(c-1)*R:
                    failures.append(dict(j=j,n0=n0,p=p,gap=z-g**(c-1)*R))
                    break
        printrows.append(dict(c=c,exact_poly_cases=need,failed=failures))
    print(json.dumps(dict(g=g,classes=printrows,seconds=round(time.monotonic()-start,3))),flush=True)

if __name__=='__main__':
    for g in range(2,36):audit(g)
