"""Exact ordered-monomial transport test for a sufficient Hessian inequality."""
from collections import Counter
from itertools import combinations
from math import factorial
from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"structural"))
from transport import Dinic

def comps(m,n):
    if n==1:
        yield (m,)
    else:
        for j in range(m+1):
            for rest in comps(m-j,n-1):
                yield (j,)+rest

def demand(n,k):
    m=2*n-2
    other=[i for i in range(n) if i not in (k,k+1)]
    out=Counter()
    for s in range(n-1):
        for selected in combinations(other,s):
            # Complement is chosen on s remaining factors. Pair derivative
            # term carries P^2 times a^n+b^n.
            beta=[2*s if i in (k,k+1) else 2+2*s+m for i in range(n)]
            for i in selected:
                beta[i]-=m+2
            for i in (k,k+1):
                beta[i]+=n
                assert sum(beta)==n*(m-1)
                ceilings=[(sum(beta[j:])+n-1)//n for j in range(n)]+[0]
                rho=tuple(a-b for a,b in zip(ceilings,ceilings[1:]))
                out[rho]+=1
                beta[i]-=n
    return out

def audit(n,k):
    r=2*n-2
    c=list(comps(r-1,n))
    ids={v:i for i,v in enumerate(c)}
    src=len(ids); sink=src+1
    din=Dinic(sink+1)
    # threshold is (2*n*(2n−1))/(r^2*2^n).
    scale_left=r*r*2**n
    scale_right=2*n*(2*n-1)*n**(r-1)
    dd=demand(n,k)
    dt=sum(dd.values())*scale_right
    for v,p in dd.items():
        din.add(src,ids[v],p*scale_right)
    for v,i in ids.items():
        ways=factorial(r-1)
        for e in v:ways//=factorial(e)
        din.add(i,sink,ways*scale_left)
        for j,e in enumerate(v[:-1]):
            if e:
                w=list(v);w[j]-=1;w[j+1]+=1
                din.add(i,ids[tuple(w)],dt)
    flow=din.flow(src,sink,dt)
    avail=din.reachable(src)
    obstruction=[(v,num) for v,num in dd.items() if ids[v] in avail]
    print(n,k,len(c),len(dd), float(Fraction(dt-flow,dt)),outstr(obstruction),flush=True)

def outstr(obs):
    if len(obs)>8:return f'{len(obs)} cut demand vectors'
    return str(obs)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        n=int(arg)
        for k in range(n-1):audit(n,k)
