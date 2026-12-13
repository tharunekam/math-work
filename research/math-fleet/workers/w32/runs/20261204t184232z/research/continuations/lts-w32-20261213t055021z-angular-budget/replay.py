"""Independent replay: expanded dot products and column-pair equality matrices.
Requires numpy. All products are bounded before int64 evaluation.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod, isqrt
import json
import numpy as np

CASES=[([(5,2),(6,1),(5,4)],2,2,1), ([(5,2),(6,1),(10,1),(14,1),(20,1)],2,2,2), ([(10,1),(14,1),(16,1),(20,1),(28,15)],3,2,2), ([(5,2),(6,1),(5,4),(10,1),(14,1),(20,1),(28,15)],2,2,3)]
UNITS=[(1,0),(0,1),(-1,0),(0,-1)]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def norm(a): return a[0]**2+a[1]**2
def gprod(xs):
    z=(1,0)
    for x in xs: z=mul(z,x)
    return z
def primitive(x,y):
    g=gcd(x,y); x//=g; y//=g
    return (-x,-y) if x<0 or (x==0 and y<0) else (x,y)
def directions(A): return Counter(primitive(b[0]-a[0],b[1]-a[1]) for a,b in combinations(A,2))
def stats(A,B):
    n=len(A); assert len(B)==n and len(set(A+B))==2*n
    R=max(map(norm,A+B)); assert 4*R<2**63
    a=np.array(A,dtype=np.int64); b=np.array(B,dtype=np.int64)
    L=np.sum(a*a,axis=1)[:,None]+np.sum(b*b,axis=1)[None,:]-2*a@b.T
    assert L.min()>0
    labels=np.unique(L); I,J=np.triu_indices(n,1)
    sides=[]
    for M in [L,L.T]:
        hits=np.count_nonzero(M[:,I]==M[:,J],axis=0)
        E=int(hits.sum()); T=int((hits*(hits-1)//2).sum())
        fs=[np.unique(row,return_counts=True)[1] for row in M]
        sides.append(dict(E=E,T=T,maxFiber=max(int(f.max()) for f in fs),maxPins=int(hits.max()),minPin=min(len(f) for f in fs)))
        assert n**3<=len(labels)*(n*n+2*E) and E*E<=len(I)*(E+2*T)
    X,Y=directions(A),directions(B)
    S=sum(v*X[primitive(-d[1],d[0])] for d,v in Y.items())
    assert all(t['T']<=S for t in sides)
    return dict(n=n,K=len(labels),G=str(int(np.gcd.reduce(labels))),R2=str(R),maxL=str(int(labels[-1])),S=S,distinctDirections=[len(X),len(Y)],sides=sides),L

def main():
    out=[]
    for pool,h,w,f in CASES:
        ps=list(map(norm,pool)); P=prod(ps); k=len(ps); g0=gprod(pool)
        assert len(set(ps))==k and all(p%4==1 and all(p%d for d in range(2,isqrt(p)+1)) for p in ps)
        tags=[]; A=[]
        for mask in range(1<<k):
            if mask.bit_count()>f: continue
            g=gprod((x,-y if mask>>j&1 else y) for j,(x,y) in enumerate(pool))
            for x,y in product(range(1,h+1),range(w)):
                A.append(mul(g,(2*x,2*y))); tags.append(mask)
        n=len(A); records=[]
        for rot,shift in product(range(2),range(4)):
            t=mul(g0,UNITS[shift]); B=[(z[0]+t[0],z[1]+t[1]) for z in map(lambda a:mul(a,UNITS[rot]),A)]
            S,L=stats(A,B); covered=0
            for j,p in enumerate(ps):
                m=np.array([not (x>>j&1) for x in tags]); chosen=L[np.ix_(m,m)]
                assert np.all(chosen%p==0); covered+=chosen.size
                if rot==1: assert np.array_equal(L[0,:]%p==0,m)
            assert int(S['R2'])<P*P and S['G']=='1'
            if rot==1: assert len(np.unique(L[0,:]))>=n-h*w+1
            records.append(dict(rotation=rot,shift=shift,covered=int(covered),edgeChecks=n*n,canonicalK=len(np.unique(L[0,:])) if rot==1 else None,**S))
        s=isqrt(2*n)+3; grid=[]
        for parity in [0,1]:
            grid.append(sorted(((x,y) for x in range(-s,s+1) for y in range(-s,s+1) if (x+y)%2==parity),key=lambda a:(norm(a),a))[:n])
        out.append(dict(pool=pool,primes=list(map(str,ps)),period=str(P),h=h,w=w,f=f,records=records,grid=stats(*grid)[0]))
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
