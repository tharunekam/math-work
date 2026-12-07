"""Exact Kronecker check for a homogeneous mixed-Gram identity of degree 3, 4, or 5."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import prod

WEIGHTS = {3:(0,1,15,18,23),4:(0,1,24,37,41),5:(0,1,16,66,72)}

@lru_cache(None)
def weights(k,d):
    assert 1<=k<=6 and d in WEIGHTS
    if k<=5:
        w=WEIGHTS[d][:k]
    else:
        w=(0,1,d+1,(d+1)**2,(d+1)**3,(d+1)**4)
    sums=[sum(row) for row in combinations_with_replacement(w,d)]
    assert len(sums)==len(set(sums))
    return w

def check(row):
    n=row["n"]; edges=list(combinations(range(n),2)); palette=row["pattern"]
    assert len(palette)==len(edges) and all(type(c)==int and c>=0 for c in palette)
    k=max(palette)+1
    assert set(palette)==set(range(k))
    scale=row["scale"]; assert type(scale)==int and scale!=0
    d=0
    for labels,power in row["product"]:
        assert len(labels) in (1,2) and len(set(labels))==len(labels)
        assert all(type(c)==int and 0<=c<k for c in labels)
        assert type(power)==int and power>=1
        d+=power
    w=weights(k,d)
    bound=abs(scale)*(2**d)
    for base,R,C,poly in row["terms"]:
        assert type(base)==int and 0<=base<n
        assert all(len(T)==3 and len(set(T))==3 and base not in T and all(type(i)==int and 0<=i<n for i in T) for T in (R,C))
        for coefficient,e in poly:
            assert type(coefficient)==int and len(e)==k and all(type(i)==int and i>=0 for i in e) and sum(e)==d-3
            bound+=162*abs(coefficient)
    bits=bound.bit_length()
    x=[1<<(bits*j) for j in w]
    dist=[[0]*n for _ in range(n)]
    for (i,j),c in zip(edges,palette):
        dist[i][j]=dist[j][i]=x[c]
    left=scale
    for labels,m in row["product"]:
        value=x[labels[0]] if len(labels)==1 else x[labels[0]]-x[labels[1]]
        left*=value**m
    right=0
    for b,R,C,poly in row["terms"]:
        v=sum(a*(1<<(bits*sum(i*j for i,j in zip(w,e)))) for a,e in poly)
        a=[[dist[b][i]+dist[b][j]-dist[i][j] for j in C] for i in R]
        det=(a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
            -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
            +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
        right+=v*det
    return left==right
