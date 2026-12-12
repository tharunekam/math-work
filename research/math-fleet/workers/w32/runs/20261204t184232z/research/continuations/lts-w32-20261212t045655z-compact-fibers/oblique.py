from collections import Counter
from itertools import product
from math import gcd, isqrt
import json
from compact import tags

def shortest(R,a,b):
    H=isqrt(2*R)
    v=min((u*u+v*v,u,v) for u in range(-H,H+1) for v in range(-H,H+1) if (u or v) and (a*u+b*v)%R==0)
    assert v[0]<=2*R
    return v[1:]

def pin(R,a,b,k,ax,ay):
    h=shortest(R,a,b); hist=Counter(); line=Counter(); pts={}
    for x in range(-ax,k-ax):
        for y in range(-ay,k-ay):
            N=(a+R*x)**2+(b+R*y)**2
            hist[N]+=1;line[N,h[0]*y-h[1]*x]+=1;pts.setdefault(N,[]).append((x,y))
    nonparallel=0; pairs=0
    for F in pts.values():
        for j,(x,y) in enumerate(F):
            for u,v in F[j+1:]:
                dx=u-x;dy=v-y;g=gcd(dx,dy)
                assert (a*(dx//g)+b*(dy//g))%R==0
                nonparallel+=h[0]*dy!=h[1]*dx;pairs+=1
    assert nonparallel==pairs-sum(z*(z-1)//2 for z in line.values())
    assert max(line.values())<=2
    N=k-1; bound=128*N*N*(N.bit_length())/R
    assert nonparallel<=bound
    return dict(R=R,c=[a,b],k=k,pin=[ax,ay],shortest=h,K=len(hist),maxFiber=max(hist.values()),nonparallel=nonparallel,pairs=pairs)

def config(groups,k,s,delta):
    T,A,B=tags(groups,delta)
    assert gcd(1+s*s,T)==1
    A=[(r,s*r%T) for r in A]; B=[(r,s*r%T) for r in B]
    n=len(A)*k*k; H=Counter(); pin_stats=[];common=0
    for a in A:
        for b in B:
            dx=b[0]-a[0];dy=b[1]-a[1];D=gcd(dx,T);R=T//D
            assert dy%D==0 and gcd((dx//D)**2+(dy//D)**2,R)==1
            for x in range(1-k,k):
                for y in range(1-k,k):
                    N=(dx+T*x)**2+(dy+T*y)**2
                    assert gcd(N,T)==D and N%(D*D)==0
                    H[N]+=(k-abs(x))*(k-abs(y));common=gcd(common,N)
            pin_stats.append(pin(R,dx//D,dy//D,k,k//2,k//2))
    assert sum(H.values())==n*n
    return dict(groups=groups,k=k,s=s,delta=delta,n=n,K=len(H),edges=n*n,gcd=common,maxPinFiber=max(x['maxFiber'] for x in pin_stats),nonparallel=sum(x['nonparallel'] for x in pin_stats),pins=pin_stats)

if __name__=='__main__':
    cfg=[config(G,k,s,d) for G,k in [([(5,13)],16), ([(5,13)],48), ([(13,17)],48), ([(5,13),(101,109)],12)] for s in [0,1,3] if gcd(1+s*s,__import__('math').prod(p for g in G for p in g))==1 for d in [1,2]]
    print(json.dumps(cfg,indent=2))
