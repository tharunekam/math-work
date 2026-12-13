from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, prod, isqrt, log
import json

CASES = [
    ([(5,1,'U'),(13,1,'V')],[4,8]),
    ([(5,1,'U'),(13,1,'V'),(17,1,'T')],[4,8,16]),
    ([(5,1,'U'),(13,1,'V'),(17,1,'T'),(29,1,'T')],[8,16,32]),
    ([(5,1,'U'),(13,1,'V'),(101,1,'T'),(109,1,'T')],[8,16,32]),
    ([(5,2,'U'),(13,1,'V'),(17,1,'T')],[8,16,32]),
    ([(5,1,'U'),(13,1,'V'),(17,1,'V'),(29,1,'T')],[8,16]),
    ([(5,1,'U'),(13,1,'U'),(17,1,'V'),(29,1,'V'),(37,1,'T')],[32,64,128]),
    ([(5,1,'U'),(13,1,'V'),(17,1,'T'),(29,1,'T'),(101,1,'T'),(109,1,'T')],[32,64,128]),
]

def norm(a):
    return a[0]**2+a[1]**2

def distance(a,b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2

def crt(vals, mods):
    x,m=0,1
    for v,q in zip(vals,mods):
        x += m*((v-x)*pow(m,-1,q)%q)
        m *= q
    return (x+m//2)%m-m//2

def build(spec,n,side):
    qs=[p**e for p,e,t in spec]
    local=[]
    for (p,e,t),q in zip(spec,qs):
        z=next(i for i in range(1,q) if (i*i+1)%q==0)
        if t=='T':
            tags=((0,0),(1,1)) if side==0 else ((0,1),(1,0))
        elif (t,side) in [('U',0),('V',1)]:
            tags=[(0,0)]
        else:
            tags=[a for j in range(1,min(q,67)) if j%p for a in ((j,0),(0,j))]
        local.append([((s+t)*pow(2,-1,q)%q,(s-t)*pow(2*z,-1,q)%q) for s,t in tags])
    pts=[(crt(xs,qs),crt(ys,qs)) for xs,ys in (zip(*v) for v in product(*local))]
    return sorted(pts,key=lambda a:(norm(a),a))[:n]

def audit(X,Y,qs,spec,L2,U,V,T):
    pairpins=defaultdict(list)
    E=0
    maxfiber=0
    for a in X:
        fibers=defaultdict(list)
        for i,b in enumerate(Y):
            fibers[distance(a,b)].append(i)
        for f in fibers.values():
            m=len(f)
            maxfiber=max(maxfiber,m)
            E+=m*(m-1)//2
            for i,j in combinations(f,2):
                pairpins[i,j].append(a)
    W=Counter()
    repeats=singles=checks=0
    for (i,j),pins in pairpins.items():
        b,c=Y[i],Y[j]
        hx,hy=c[0]-b[0],c[1]-b[1]
        Q=prod(q for q,(_,_,t) in zip(qs,spec) if t=='T' and hx%q==hy%q==0)
        M=len(pins)
        W[Q]+=M
        g=gcd(hx,hy)
        u=(hx//g,hy//g)
        assert g%(Q*V)==norm(u)%(Q*V)==0
        checks+=1
        if M==1:
            singles+=1
            continue
        repeats+=1
        a0=pins[0]
        ts=[]
        for a in pins:
            h=(a[0]-a0[0],a[1]-a0[1])
            t=h[1]//u[0] if u[0] else -h[0]//u[1]
            assert h==(-t*u[1],t*u[0]) and t%(Q*U)==0
            ts.append(t//(Q*U))
            checks+=1
        C=M*(M-1)//2
        F=M*M//4
        assert L2**C >= (U*U*Q**3*V)**C*(T//Q)**(2*(C-F))
        checks+=1
        for q,(_,_,typ) in zip(qs,spec):
            if typ=='T' and Q%q:
                assert len({t%q for t in ts})<=2
    assert E==sum(map(len,pairpins.values()))
    return dict(E=str(E),repeated=repeats,singles=singles,maxM=max(map(len,pairpins.values()),default=0),maxFiber=maxfiber,checks=checks,weights={str(k):v for k,v in W.items()})

def run(spec,n):
    qs=[p**e for p,e,t in spec]
    P=prod(qs)
    U,V,T=(prod(q for q,(_,_,s) in zip(qs,spec) if s==t) for t in 'UVT')
    A,B=build(spec,n,0),build(spec,n,1)
    assert len(A)==len(B)==n and len(set(A+B))==2*n
    L2=4*max(map(norm,A+B))
    ds=Counter(distance(a,b) for a,b in product(A,B))
    G=gcd(*ds)
    primechecks=0
    for a,b in product(A,B):
        d=distance(a,b)
        for (p,e,t),q in zip(spec,qs):
            assert d%q==0 and ((a[0]-b[0])%p or (a[1]-b[1])%p)
            primechecks+=1
    w=isqrt(2*n-1)+1
    grid=[(x,y) for y in range(w) for x in range(w)]
    ga=[a for a in grid if sum(a)%2==0][:n]
    gb=[a for a in grid if sum(a)%2==1][:n]
    assert len(ga)==len(gb)==n
    return dict(spec=spec,n=n,P=str(P),U=str(U),V=str(V),T=str(T),L2=str(L2),subperiod=L2<P*P,edges=n*n,K=len(ds),gcd=str(G),primeChecks=primechecks,gridK=len({distance(a,b) for a,b in product(ga,gb)}),A=audit(A,B,qs,spec,L2,U,V,T),B=audit(B,A,qs,spec,L2,V,U,T))

if __name__=='__main__':
    print(json.dumps([run(spec,n) for spec,ns in CASES for n in ns],indent=2))
