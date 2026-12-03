"""Exact top-block raw orbit-majorization audit for the ORIGINAL quotient."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import accumulate
from math import comb
import json,sys,time
from parabolic_transport import summands,Dinic

def audit(n,h):
    start=time.monotonic();k=n-1-h;r=2*n-2
    L=Counter();Z=Counter();W=2**n*n*r;V=n**r
    def sh(a,b,below):return (b,a)+below if h!=1 else tuple(sorted((a,b),reverse=True))+below
    for u in range(r):
        for below,c in summands(k,u):
            pl=tuple(n*x for x in below)
            for v in range(r-u):
                w=r-1-u-v
                mass=comb(r-1,u)*c*comb(r-1-u,v)*h**w*W
                for j in range(n-1):L[sh(n*v+j,n*w+n-2-j,pl)]+=mass
    for l in range(k+1):
        for top in range(h):
            s=l+top;mass=comb(k,l)*comb(h-1,top)*V
            ph=r+2*s;lo=2*s-2
            below=(ph,)*(k-l)+(lo,)*l
            p0=2*s;bb=2*s+ph*(h-1-top)+lo*top
            plus=lambda j:tuple(x+j for x in below)
            for j in range(r+1):
                Z[sh(p0+j,bb+r-j+2*(h-1),plus(2))]+=mass*2*n
            L[sh(p0+r-1,bb+r-1,below)]+=mass*(r+2*s)
            L[sh(p0+1,bb+1+4*(h-1),plus(4))]+=mass*(2+2*s)
            if s:
                L[sh(p0+2*n-1,bb-1+2*(h-1),plus(2))]+=mass*2*s
                L[sh(p0-1,bb+2*n-1+2*(h-1),plus(2))]+=mass*2*s
    assert all(sum(x)==n*r-2 and min(x)>=0 for x in (list(L)+list(Z)))
    # Classwise cancellation is exact, and supply/demand can use positive slack.
    U=Counter(L);U.subtract(Z)
    pos={tuple(accumulate(s)[:-1]) if False else s:v for s,v in U.items() if v>0}
    neg={s:-v for s,v in U.items() if v<0}
    req=list(neg)
    ne=[tuple(accumulate(a))[:-1] for a in req]
    caps=Counter()
    for sh,v in pos.items():
        a=tuple(accumulate(sh));mask=sum(1<<i for i,c in enumerate(ne) if all(x>=y for x,y in zip(a,c)))
        caps[mask]+=v
    src=len(ne)+len(caps);sink=src+1;net=Dinic(sink+1)
    demand=sum(neg.values())
    for i,u in enumerate(req):net.add(src,i,neg[u])
    for j,(ms,v) in enumerate(caps.items()):
        adr=len(ne)+j;net.add(adr,sink,v)
        for i in range(len(ne)):
            if ms>>i&1:net.add(i,adr,demand)
    val=net.flow(src,sink,demand)
    print(json.dumps(dict(n=n,h=h,degree=n*r-2,positive=len(pos),negative=len(neg),flow_pass=val==demand,
        deficit=demand-val,seconds=round(time.monotonic()-start,3))),flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
    for h in range(1,n):audit(n,h)
