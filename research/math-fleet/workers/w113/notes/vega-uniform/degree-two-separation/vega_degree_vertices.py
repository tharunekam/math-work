"""Vertices of the minimum-degree polytope of a labelled Vega host."""
from fractions import Fraction as F
from itertools import combinations

def inverse(m):
    n=len(m);a=[[F(x) for x in v]+[F(i==j) for j in range(n)] for i,v in enumerate(m)]
    for j in range(n):
        k=next((i for i in range(j,n) if a[i][j]),None)
        if k is None:return None
        a[j],a[k]=a[k],a[j]
        u=a[j][j];a[j]=[x/u for x in a[j]]
        for i,v in enumerate(a):
            if i!=j and v[j]:
                d=v[j];a[i]=[x-d*y for x,y in zip(v,a[j])]
    return [row[n:] for row in a]

def degree_vertices(rows,vs,t):
    A=[[F((rows[v]>>u)&1) for u in vs] for v in vs];n=len(vs)
    inv=inverse(A);assert inv
    h=[sum(row) for row in inv];rho=1/sum(h)
    assert all(v>0 for v in h)
    if t>rho:return [],rho
    corners=[tuple(t*h[v]+(1-t/rho)*inv[v][j]/h[j] for v in range(n)) for j in range(n)]
    cuts=[j for j in range(n) if any(w[j]<0 for w in corners)]
    actual={w for w in corners if min(w)>=0}
    for s in range(1,len(cuts)+1):
        for subset in combinations(range(n),s+1):
            cand=[p for p in cuts if min(corners[j][p] for j in subset)<0<max(corners[j][p] for j in subset)]
            for chosen in combinations(cand,s):
                m=[[1]*(s+1)]+[[corners[j][p] for j in subset] for p in chosen]
                mi=inverse(m)
                if mi is None:continue
                coeff=[v[0] for v in mi]
                if min(coeff)<=0:continue
                w=tuple(sum(v*corners[j][p] for v,j in zip(coeff,subset)) for p in range(n))
                if min(w)>=0:actual.add(w)
    for w in actual:
        assert sum(w)==1 and min(sum(v*u for v,u in zip(row,w)) for row in A)>=t
    return sorted(actual),rho

