from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt, prod
import json

blocks = ((5,13,17),(101,109,113))
primes = sum(blocks, ())
q, T = prod(primes), 256
N = lambda z: z[0]**2 + z[1]**2
D = lambda a,b: (a[0]-b[0],a[1]-b[1])
P = lambda a,b: (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
factors = [next((x,isqrt(p-x*x)) for x in range(1,isqrt(p)+1)
                if isqrt(p-x*x)**2==p-x*x) for p in primes]
words = [tuple(i for part in pair for i in part)
         for pair in product(*[([()] + [(i,) for i in block]) for block in (range(3),range(3,6))])]
points=set()
for word in words:
    a=(1,0)
    for i,(x,y) in enumerate(factors):
        a=P(a,(x,-y if i in word else y))
    for x in range(-isqrt(T),isqrt(T)+1):
        for y in range(-isqrt(T-x*x),isqrt(T-x*x)+1):
            if x or y: points.add(P(a,(x,y)))
assert all(N(z)%q==0 and 0<N(z)<=q*T for z in points)
colors=[sorted(z for z in points if sum(z)%2==r) for r in (0,1)]
centers=[(0,0),(7*isqrt(q),4*isqrt(q))]
rows=[]
for ci,center in enumerate(centers):
    for n in (128,256,512):
        A,B=[sorted(C,key=lambda z:(N(D(z,center)),z))[:n] for C in colors]
        assert len(A)==len(B)==n and not set(A)&set(B)
        palette=Counter(N(D(a,b)) for a in A for b in B)
        gspec=gcd(*palette)
        uncovered=sum(mult for d,mult in palette.items() for block in blocks if all(d%p for p in block))
        Etotal=groups=nonG=nonF=unitPins=unitEnergy=0
        minRow=n; maxFiber=0; minU=T
        for C,Opp in ((A,B),(B,A)):
            for a in C:
                U=N(a)//q; Z=gcd(q,gcd(*a)); minU=min(minU,U)
                bins=defaultdict(list)
                for b in Opp: bins[N(D(a,b))].append(b)
                en=sum(len(L)*(len(L)-1) for L in bins.values())
                Etotal+=en; minRow=min(minRow,len(bins)); maxFiber=max(maxFiber,max(map(len,bins.values())))
                if U==1: unitPins+=1; unitEnergy=max(unitEnergy,en)
                assert n*n<=len(palette)*(n+en)
                diffs=defaultdict(list)
                for L in bins.values():
                    for b,c in combinations(L,2):
                        for u,v in ((b,c),(c,b)):
                            x,y=D(u,v); g=gcd(x,y); d=(x//g,y//g); M=N(d); h=a[0]*d[0]+a[1]*d[1]
                            G=q//gcd(q,h); E=gcd(q//G,M); F=q//(E*G)
                            assert Z%F==g%G==0 and E*F*G==q
                            assert 2*g*h==N(u)-N(v) and g*g*M<=4*q*T
                            assert (q//E)*((g//G)**2)*(M//E)<=4*T*F*F
                            diffs[(x,y)].append(u)
                            nonG+=G>1; nonF+=F>1
                for (x,y),L in diffs.items():
                    g=gcd(x,y); d=(x//g,y//g); M=N(d); h=a[0]*d[0]+a[1]*d[1]
                    G=q//gcd(q,h); mult=2**sum(G%p==0 for p in primes); cnt=len(L)
                    assert len(set(L))==cnt
                    if cnt>mult: assert (cnt-mult)**2*G**2*M<=4*mult**2*q*T
                    for p in primes:
                        if G%p==0: assert len({(z[0]%p,z[1]%p) for z in L})<=2
                    groups+=1
        rows.append(dict(centerId=ci,n=n,K=len(palette),spectrumGcd=gspec,uncovered=uncovered,
                         energy=Etotal,max=maxFiber,minRow=minRow,minU=minU,unitPins=unitPins,unitEnergy=unitEnergy,
                         triplePartitions=Etotal,groupChecks=groups,nontrivialG=nonG,nontrivialF=nonF,
                         maxNorm=max(map(N,A+B)),maxWindowNorm=max(N(D(z,center)) for z in A+B)))
print(json.dumps(dict(blocks=blocks,q=q,T=T,centers=centers,candidates=len(points),even=len(colors[0]),odd=len(colors[1]),out=rows),indent=2))
