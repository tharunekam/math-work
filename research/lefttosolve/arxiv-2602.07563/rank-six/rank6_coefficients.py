"""Bivariate polynomial family for the rank-six reduction, inherited verbatim
from the verified rank-five original-recurrence construction except rank/degree.
Both exact divisions and swap symmetry are checked."""
from functools import lru_cache
from itertools import product
from math import comb,prod,gcd
from sympy.polys.rings import ring
from sympy import ZZ
R,m,n,z=ring('m,n,z',ZZ)
rank=6
degree=15
@lru_cache(None)
def actual():
    nodes=[(i,j) for i in range(1,rank+1) for j in range(i+1)]
    diag={};prefix={(0,0):R.one};num={(0,0):R.one};old=R.one
    for i,j in nodes:
        h=n-rank+i
        if j==i:
            d=h
            edges={(i,j-1):z,(i-1,j-1):h}
        else:
            d=(m-j)*h-(i-j)*z
            edges={(i-1,j):h}
            if j:
                edges[i,j-1]=(i-j+1)*(m-j)*z
                edges[i-1,j-1]=(m-j)*h
        num[i,j]=sum(c*old.exquo(prefix[v])*num[v] for v,c in edges.items())
        prefix[i,j]=old*d
        old=prefix[i,j]
    H=prod((n-rank+i for i in range(1,rank+1)),start=R.one)
    out=num[rank,rank].exquo(H)
    Q=prod(((m-a)*(n-b)-(rank-a-b)*z for a in range(rank) for b in range(rank-a)),start=R.one)
    assert old==H*Q
    assert out.evaluate(z,0)==Q.evaluate(z,0)
    assert all(0<=i+k-rank<=degree and 0<=j+k-rank<=degree and 0<=k<=degree for i,j,k in out)
    return out

@lru_cache(None)
def offset():
    P=actual()
    result={(A,B):[0]*(degree+1) for A in range(degree+1) for B in range(degree+1)}
    for (i,j,k),c in P.items():
        a=i+k-rank;b=j+k-rank
        for A in range(a+1):
            for B in range(b+1):
                result[A,B][k]+=int(c)*rank**(degree-k+a+b-A-B)*comb(a,A)*comb(b,B)
    assert all(result[A,B]==result[B,A] for A,B in result)
    return result

def square():
    s=offset()[0,0]
    G=gcd(*s)
    return [a//G for a in s]

if __name__=='__main__':
    import numpy as np
    coeff=square()
    print('raw coefficients',len(actual()),'square primitive:',coeff)
    print('first square roots',sorted(np.roots(coeff[::-1]),key=abs)[:6])
