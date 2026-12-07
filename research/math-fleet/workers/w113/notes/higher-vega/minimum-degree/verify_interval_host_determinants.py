"""Replay bordered degree-height determinants on the original Vega adjacency."""
from itertools import combinations
from math import comb, isqrt
import json
import random

def determinant(A):
    a=[row[:] for row in A];n=len(a);p=1;s=1
    if n==0:return 1
    for k in range(n-1):
        if not a[k][k]:
            j=next((i for i in range(k+1,n) if a[i][k]),None)
            if j is None:return 0
            a[k],a[j]=a[j],a[k];s=-s
        v=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=a[i][j]*v-a[i][k]*a[k][j]
                assert x%p==0
                a[i][j]=x//p
        p=v
    return s*a[-1][-1]

def vega(i,mu,nu):
    n=3*i-1
    g=[[0]*(n+8) for _ in range(n+8)]
    def edge(a,b):g[a][b]=g[b][a]=1
    for a in range(n):
        for j in range(i,2*i):edge(a,(a+j)%n)
        for h in (a//i,a//i+3):edge(a,n+h)
    for j in range(6):
        order=[0,4,2,3,1,5]
        edge(n+order[j],n+order[(j+1)%6])
    for j in range(6):edge(n+j,n+6+j//3)
    edge(n+6,n+7)
    ids=[a for a in range(n+8) if not (mu and a==n+7) and not(nu and a==2*i-1)]
    return g,ids,n

def check():
    rng=random.Random(113); regular=partial=0; best=0
    for i in range(2,9):
      for mu in range(2):
       for nu in range(2):
        A,ids,n=vega(i,mu,nu)
        for t in range(75):
            p=rng.randint(1,min(14,len(ids)))
            R=rng.sample(ids,p); S=sorted(rng.sample(ids,p)); core=[j for j in S if j<n]
            j=p-len(core)
            M=[[A[r][s] for s in S] for r in R]
            full=[row+[1] for row in M]+[[1]*p+[0]]
            Q=abs(determinant(full)); best=max(best,Q)
            assert Q*Q*4**(p+1)<=(p+2)**(p+2)
            if core:
                Z=[]
                for row in M:
                    ordinary=row[:len(core)];extra=row[len(core):]
                    differences=[a-b for a,b in zip(ordinary,ordinary[1:])]
                    assert differences.count(1)<=1 and differences.count(-1)<=1
                    Z.append(differences+[v-ordinary[-1] for v in extra]+[1])
                assert abs(determinant(Z))==Q
                assert Q*Q <= comb(p,j+1)**2*(j+1)**(j+1)
                partial+=1
            else:
                assert Q*Q<=(p+1)**(p+1)
                regular+=1
    return dict(circular_bordered_systems=partial,pure_exterior_systems=regular,
                max_sample_bordered_determinant=best,vega_indices='2..8',variants=4)
if __name__=='__main__':print(json.dumps(check(),sort_keys=True))
