"""Exact block-symmetric majorization flow for L−Z on a fully ordered chain."""
from math import comb,factorial
from collections import Counter,defaultdict
from itertools import accumulate
from fractions import Fraction
from pathlib import Path
import sys,time,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structural'))
from transport import partitions,Dinic
from functools import lru_cache

@lru_cache(None)
def summands(g,total):
    if g==0:return [((),1)] if total==0 else []
    ways=[]
    for p in partitions(total,length=g):
        v=p+(0,)*(g-len(p))
        den=1
        for a in v:den*=factorial(a)
        for c in Counter(v).values():den*=factorial(c)
        ways.append((v, factorial(total)*factorial(g)//den))
    return ways

def supplies(n,k):
    r=2*n-2;q=n-k-2;out=Counter()
    for lo in range(r):
     for hi in range(r-lo):
      pair=r-1-lo-hi
      mm=comb(r-1,lo)*comb(r-1-lo,hi)
      for a in range(pair+1):
       b=pair-a
       for j in range(n-1):
        x=tuple(sorted((n*a+j,n*b+n-2-j),reverse=True))
        z=mm*comb(pair,a)
        for bot,sw in summands(k,lo):
         for top,tw in summands(q,hi):
          v=tuple(n*c for c in top)+x+tuple(n*c for c in bot)
          out[v]+=sw*tw*z
    assert sum(out.values())==(n-1)*n**(r-1)
    return out

def requirements(n,k):
    r=2*n-2;q=n-k-2;out=Counter()
    for ll in range(k+1):
     for hh in range(q+1):
      s=ll+hh;eh=2*n+2*s;el=2*s
      for j in range(r+1):
       pair=tuple(sorted((2*s+j,2*s+r-j),reverse=True))
       v=(eh,)*(q-hh)+(el,)*hh+pair+(eh,)*(k-ll)+(el,)*ll
       out[v]+=comb(k,ll)*comb(q,hh)
    assert sum(out.values())==2**(n-2)*(r+1)
    return out

def audit(n,k):
    start=time.monotonic();r=2*n-2
    L=supplies(n,k);Z=requirements(n,k)
    denom=2**n*n**r
    weightL=2**n*r*n;weightZ=2*n**(r+1)
    z=list(Z);corners=[tuple(accumulate(sh))[:-1] for sh in z]
    supply=defaultdict(int)
    for sh,num in L.items():
        c=tuple(accumulate(sh))
        mask=sum(1<<i for i,v in enumerate(corners) if all(a>=b for a,b in zip(c,v)))
        supply[mask]+=num*weightL
    np=len(supply);nf=len(z);src=np+nf;sink=src+1
    network=Dinic(sink+1)
    total=weightZ*sum(Z.values())
    for i,v in enumerate(z):network.add(src,i,Z[v]*weightZ)
    for a,(mask,num) in enumerate(supply.items()):
        j=nf+a
        network.add(j,sink,num)
        for i in range(nf):
            if mask>>i&1:network.add(i,j,total)
    flow=network.flow(src,sink,total)
    nodes=network.reachable(src)
    obs=[z[i] for i in range(nf) if i in nodes]
    print(json.dumps(dict(n=n,k=k,positive_orbits=len(L),need_orbits=len(Z),masks=np,deficit=str(Fraction(total-flow,total)),
      cut_count=len(obs),example=obs[:1],seconds=round(time.monotonic()-start,3))),flush=True)

if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
    for k in range(n-1):audit(n,k)
