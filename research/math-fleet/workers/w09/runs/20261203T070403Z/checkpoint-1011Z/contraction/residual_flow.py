"""Exact residual minimum-translation certificates using sparse Muirhead edges."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
from math import comb,factorial
import sys,json,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structural'))
from transport import partitions,Dinic
from minshift import coefficient as original_coefficient

def calc(n):
    r=2*n-2
    @lru_cache(None)
    def C(a,b):return comb(a,b) if a>=b>=0 else 0
    @lru_cache(None)
    def lhs(p):
        if not p:return (1,)+(0,)*r
        q=lhs(p[:-1]);b=p[-1];v=[0]*(r+1)
        for t,x in enumerate(q):
            if x:
                for k in range((b+n-1)//n,r-t+1):
                    v[t+k]+=x*C(r-t,k)*C(n*k,b)
        return tuple(v)
    @lru_cache(None)
    def rhs(p,s):
        if not p:return (1,)
        q=rhs(p[:-1],s);b=p[-1];a=C(2*(n-1-s),b);c=C(2*(2*n-1-s),b)
        return (a*q[0],)+tuple(a*y+c*x for x,y in zip(q,q[1:]))+(c*q[-1],)
    def coef(p):
        L=sum(x*(n-len(p))**(r-k) for k,x in enumerate(lhs(p)))
        R=0
        for s in range(n):
            R+=(1+(s==0))*sum(y*C(n-len(p),s-j) for j,y in enumerate(rhs(p,s)))
        return 2**n*L-n**r*R
    return coef

def layer(n,d,coef):
    m=n-1
    pp=list(partitions(d,length=m))
    ids={p:i for i,p in enumerate(pp)}; src=len(pp);sink=src+1; net=Dinic(sink+1)
    mass=[];maxflow=0
    for p,i in ids.items():
        orbit=factorial(m)//factorial(m-len(p))
        for v in Counter(p).values():orbit//=factorial(v)
        val=coef(p)*orbit
        mass.append(val)
        if val<0:
            net.add(i,sink,-val)
            maxflow-=val
        elif val:net.add(src,i,val)
    if not maxflow:return dict(n=n,s=d,shapes=len(pp),passed=True,deficit=0)
    for p,i in ids.items():
        vals=set(p)
        if len(p)<m:vals.add(0)
        for a in vals:
            for b in vals:
                if a<b+2:continue
                q=list(p);q.remove(a)
                if b:q.remove(b)
                q.extend([a-1,b+1]);q.sort(reverse=True)
                net.add(i,ids[tuple(q)],maxflow)
    deficit=maxflow-net.flow(src,sink,maxflow)
    return dict(n=n,s=d,shapes=len(pp),passed=deficit==0,deficit=deficit)

if __name__=='__main__':
    rows={v['n']:v for v in map(json.loads,open(Path(__file__).with_name('anchor-flow-finite.jsonl')))}
    for n in map(int,sys.argv[1:]):
        start=time.monotonic();coef=calc(n);D=2*n*(n-1)
        for s in range(D+1):
            if D-s in rows[n]['passing']:continue
            result=layer(n,s,coef);result['seconds_cumulative']=round(time.monotonic()-start,1)
            print(json.dumps(result),flush=True)
