"""Seek a common safe interpolation of halves at the exact 9-vertex polytope vertices."""
from itertools import combinations
import numpy as np
from poly import *

G=np.zeros((N,N),dtype=int)
for i,j in EDGES:G[i,j]=G[j,i]=1
V=np.array([[int(x*30) for x in p] for p in vertices()])
assert all(sum(v)==30 for v in V)


def halves(v):
    sol=set()
    for m in range(1<<N):
        x=[v[i] if m>>i&1 else 0 for i in range(N)]
        r=15-sum(x)
        if r<0:continue
        for j in vs(MASK^m):
            if r<=v[j]:
                y=x.copy();y[j]=r
                if sum(2*y[i]*y[k] for i,k in EDGES)<=36:
                    sol.add(tuple(y))
    return np.array(sorted(sol),dtype=int)

H=[halves(v) for v in V]
compat={}
for i,j in combinations(range(len(V)),2):
    ok=H[i]@G@H[j].T<=36
    def packed(a):return [int.from_bytes(np.packbits(row,bitorder='little').tobytes(),'little') for row in a]
    compat[i,j]=packed(ok);compat[j,i]=packed(ok.T)


def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b

def search(ids,budget=20000):
    ids=tuple(ids);steps=[0]
    def reduce(D):
        queue=list(ids)
        while queue:
            i=queue.pop()
            for j in ids:
                if i==j:continue
                nxt=0
                for a in bits(D[i]):
                    nxt|=compat[i,j][a]
                    if nxt&D[j]==D[j]:break
                d=D[j]&nxt
                if not d:return False
                if d!=D[j]:D[j]=d;queue.append(j)
        return True
    def solve(D):
        steps[0]+=1
        if steps[0]>budget:return None
        if not reduce(D):return None
        non=[i for i in ids if D[i].bit_count()>1]
        if not non:return {i:D[i].bit_length()-1 for i in ids}
        k=min(non,key=lambda i:D[i].bit_count())
        rank=lambda a:sum((D[j]&compat[k,j][a]).bit_count() for j in ids if j!=k)
        for a in sorted(bits(D[k]),key=rank,reverse=True):
            dd=D.copy();dd[k]=1<<a
            ans=solve(dd)
            if ans is not None:return ans
            if steps[0]>budget:return None
        return None
    result=solve({i:(1<<len(H[i]))-1 for i in ids})
    return result,steps[0]


if __name__=='__main__':
    print('candidate counts',list(map(len,H)),flush=True)
    sol,steps=search(range(len(V)),10000)
    print('full',sol,'steps',steps,flush=True)
