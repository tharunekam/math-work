"""Exact stochastic order of number of distinct labels at every sample prefix for H2 vs iid."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structural'))
from transport import right_measure,Dinic
from fractions import Fraction
from math import factorial, lcm
from functools import lru_cache
from collections import Counter

def shape_measure(shape):
    n=len(shape); r=sum(shape); C=Counter(shape)
    @lru_cache(None)
    def rec(t,U):
        if t==r:return {0:1}
        free=r-t-sum(c*k for c,k in enumerate(U))
        out=Counter()
        if free:
            for w,v in rec(t+1,U).items():
                out[w]+=free*v
        bit=1<<(r-1-t)
        for c,k in enumerate(U):
            if not c or not k:continue
            nxt=list(U);nxt[c]-=1
            for w,v in rec(t+1,tuple(nxt)).items():
                out[bit|w]+=c*k*v
        return dict(out)
    return rec(0,tuple(C[c] for c in range(max(shape)+1)))

def iid(n,r):
    @lru_cache(None)
    def rec(t,k):
        if t==r:return {0:1}
        d={w:k*v for w,v in rec(t+1,k).items()} if k else {}
        if k<n:
            b=1<<(r-1-t)
            for w,v in rec(t+1,k+1).items():
                d[w|b]=(n-k)*v
        return d
    return rec(0,0)

def check(n):
    r=2*n-2
    left=iid(n,r)
    sh=right_measure(n)
    den=lcm(*(p.denominator for p in sh.values()))*factorial(r)
    common=lcm(n**r,den)
    wt=Counter({w:-v*(common//n**r) for w,v in left.items()})
    for sh,p in sh.items():
        for w,v in shape_measure(sh).items():
            wt[w]+=int(Fraction(common*p*v,factorial(r)))
    assert sum(wt.values())==0
    ids={w:i for i,w in enumerate(wt)}
    s,t=len(ids),len(ids)+1
    flow=Dinic(t+1); supply=0
    for w,v in wt.items():
        ix=ids[w]
        if v>0:
            flow.add(s,ix,v);supply+=v
        elif v<0:flow.add(ix,t,-v)
        for i in range(r-1):
            if (w>>i)&3==2:
                dest=w^(3<<i)
                if dest in ids: flow.add(ix,ids[dest],common)
        if w&1:
            dest=w^1
            if dest in ids:flow.add(ix,ids[dest],common)
    # local class has max_flow(source,sink) or flow?
    val=flow.flow(s,t,supply)
    print(n,len(wt),Fraction(supply-val,common),flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):check(n)
