from itertools import product
from collections import Counter, defaultdict
from math import gcd, prod, isqrt
import json
P=((5,13,17,29),(101,109,113,137)); primes=sum(P,()); q=prod(primes)
def mul(z,w):
    x,y=z; u,v=w; return x*u-y*v,x*v+y*u
def split(p):
    for x in range(1,isqrt(p)+1):
        y=isqrt(p-x*x)
        if y>=x and x*x+y*y==p: return x,y
    raise ValueError(p)
def make():
    pools=[[],[]]
    for f,g in product(*P):
        Z=f*g; pool=set()
        for flips in product((0,)+tuple(p for p in P[0] if p!=f),(0,)+tuple(p for p in P[1] if p!=g)):
            z=(1,0)
            for p in primes:
                if p in (f,g): w=p,0
                else:
                    x,y=split(p); w=x,-y if p in flips else y
                z=mul(z,w)
            for v,u in product(((1,0),(1,1)),((1,0),(0,1),(-1,0),(0,-1))):
                x,y=mul(mul(z,v),u); N=x*x+y*y; U=N//q
                assert N%q==0 and gcd(q,gcd(x,y))==Z and U in (Z,2*Z)
                pool.add((x,y,Z,U))
        for c in range(2):
            pools[c].append(sorted((z for z in pool if (z[1]>0 or (z[1]==0 and z[0]>0))==(c==0)),key=lambda z:(abs(z[1]),-z[0])))
    return pools

def distance(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2
pools=make()
for n in (128,256,512):
    A,B=[[z for t in pool for z in t[:n//16]] for pool in pools]; assert len(set(A+B))==2*n
    palette={distance(a,b) for a,b in product(A,B)}; G=0
    for d in palette:
        G=gcd(G,d)
        assert all(any(d%p==0 for p in block) for block in P)
    ordered=same=0; tail=[0]*4; maxfiber=0; minpin=n; maxg=0
    for X,Y in ((A,B),(B,A)):
        for a in X:
            fibers=defaultdict(list)
            for b in Y: fibers[distance(a,b)].append(b)
            minpin=min(minpin,len(fibers))
            for bs in fibers.values():
                maxfiber=max(maxfiber,len(bs))
                for i,b in enumerate(bs):
                    for c in bs[i+1:]:
                        ordered+=2; same+=2*(b[3]==c[3]); gu=gcd(b[3],c[3]); gz=gcd(b[2],c[2]); maxg=max(maxg,gu)
                        assert gz*(b[3]//b[2])*(c[3]//c[2])%gu==0
                        for j,d in enumerate((5,50,500,1000)): tail[j]+=2*(gu>=d)
    print(json.dumps(dict(n=n,K=len(palette),spectrum_gcd=G,ordered=ordered,sameRadius=same,tail=tail,maxFiber=maxfiber,minPin=minpin,maxRadGcd=maxg)))
