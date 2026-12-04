"""Exact jacobian arithmetic over Z/p² for one smooth plane quintic."""
import functools
import itertools
import json
import sys

import numpy as np

p = int(sys.argv[1]) if len(sys.argv)>1 else 7
mod = p*p
order = {7:10942, 11:32349, 13:57810, 17:176790, 19:232204}[p]

def rr(a, *, null=False):
    M = np.array(a,dtype=np.int64) % mod
    height,width=M.shape
    pivots=[]; r=0
    for col in range(width):
        candidates=np.flatnonzero(M[r:,col]%p)
        if not len(candidates):continue
        s=r+candidates[0]
        if s!=r: M[[r,s]]=M[[s,r]]
        M[r] = M[r]*pow(int(M[r,col]),-1,mod)%mod
        v=M[:,col].copy()
        v[r]=0
        M=(M-v[:,None]*M[r])%mod
        pivots.append(col);r+=1
        if r==height:break
    if np.any(M[r:]): raise ArithmeticError("nonfree kernel",M[r:].shape)
    if not null:return M[:r]
    free=[j for j in range(width) if j not in pivots]
    Z=np.zeros((len(free),width),dtype=np.int64)
    Z[:,free]=np.eye(len(free),dtype=np.int64)
    Z[:,pivots]=-M[:r,free].T%mod
    return Z

def ker(a):return rr(a,null=True)

@functools.cache
def mons(d):return tuple((i-j,j) for i in range(3*d+1) for j in range(min(i,4)+1))
def eye(d):return np.eye(len(mons(d)),dtype=np.int64)
@functools.cache
def reduce_mono(i,j):
    if j<5:return {(i,j):1}
    C={}
    for k,l,n in [(i,j-2,5),(i,j-4,-4),(i+5,j-5,2),(i+3,j-5,-10),(i+1,j-5,8)]:
        for uv,h in reduce_mono(k,l).items():C[uv]=C.get(uv,0)+h*n
    return C

@functools.cache
def tensor(a,b):
    ma,mb,mc=mons(a),mons(b),mons(a+b); ix={v:i for i,v in enumerate(mc)}
    M=np.zeros((len(ma),len(mb),len(mc)),dtype=np.int64)
    for k,(i,j) in enumerate(ma):
        for h,(s,t) in enumerate(mb):
            for uv,v in reduce_mono(i+s,j+t).items():M[k,h,ix[uv]]=v%mod
    return M
def ten(A,a,b):
    T=tensor(a,b)
    return ((A@T.reshape(T.shape[0],-1))%mod).reshape(len(A),*T.shape[1:])
def prod(A,a,B,b):
    return rr((B@ten(A,a,b)).reshape(-1,len(mons(a+b))))
def divspace(V,n,W,m):
    z=ker(V)
    cons=(ten(W,m,n-m)@z.T).transpose((0,2,1))
    return ker(cons.reshape(-1,len(mons(n-m))))
def flip(A,B):
    P=prod(A,2,B,2)
    assert len(P)==25
    T=divspace(P,4,eye(1),1)
    assert len(T)==10
    v=T[:1]
    target=prod(v,3,eye(2),2)
    C=divspace(target,5,T,3)
    assert len(C)==10
    return C
def ev(d,pts):
    return np.array([[pow(x,i,mod)*pow(y,j,mod)%mod for i,j in mons(d)]for x,y in pts],dtype=np.int64)

def row(a):
    # Evaluate the polynomial at x=a and reduce in the five-dimensional coordinate algebra of its vertical line.
    return np.array([[pow(a,i,mod) if j==k else 0 for i,j in mons(2)]for k in range(5)])
d0=np.array([[{(3,0):1,(2,0):-7,(1,0):12}.get(v,0) for v in mons(1)]],dtype=np.int64)
Id=prod(d0,1,eye(1),1)
def point(P):
    r=np.concatenate((row(3),row(4),ev(2,[(0,y)for y in [-2,-1,1,2]]+[P])),axis=0)
    A=ker(r)
    assert len(A)==10
    return A

def add(A,B):return flip(flip(A,B),Id)
def mul(A,k):
    # Signed binary expansion with addflip for doublings and additions.
    if k==0:return Id
    if k==1:return A
    B=A
    s=1
    nA=flip(A,Id)
    for i in bin(k)[3:]:
        B=flip(B,B); s=-s
        if i=='1':
            B=flip(B,A if s==1 else nA);s=-s
    return B if s==1 else flip(B,Id)
def anti(P):
    nP=point(tuple(-v for v in P))
    return flip(flip(point(P),flip(nP,Id)),Id)

def residual(A,E):
    W=prod(A,2,E,2)
    V=divspace(W,4,eye(2),2)
    assert len(V)==1
    T=divspace(W,4,eye(1),1)
    assert len(T)==16
    target=prod(V,2,eye(3),3)
    ans=divspace(target,5,T,3)
    assert len(ans)==19
    return ans

def rank_minor(matrix):
    V=matrix.copy()
    indices=[]
    for j in range(V.shape[1]):
        if len(indices)==len(V):
            break
        i=len(indices)
        candidates=np.flatnonzero(V[i:,j]%p)
        if not len(candidates):
            continue
        k=i+candidates[0]
        V[[i,k]]=V[[k,i]]
        V[i]=V[i]*pow(int(V[i,j]),-1,p)%p
        c=V[:,j].copy()
        c[i]=0
        V=(V-c[:,None]*V[i])%p
        indices.append(j)
    return indices

def main():
    e=[(0,-2),(1,2),(2,1),(1,-1),(0,-1),(2,-2),(0,0),(2,-1),(-1,2)]
    E=ker(ev(2,e))
    R0=residual(Id,E)
    def tangent(Z):
        R=residual(Z,E)
        assert np.all((R-R0)%p==0)
        return ((R-R0)%mod//p).ravel()
    points=[(1,0),(1,1),(1,-1),(1,2)]
    classes=[mul(anti(P),order) for P in points]
    tangents=np.array([tangent(Z) for Z in classes])
    for i,j in [(0,0),(0,1),(2,3)]:
        assert np.all((tangent(add(classes[i],classes[j]))-tangents[i]-tangents[j])%p==0)
    cols=rank_minor(tangents)
    assert len(cols)==4
    compact=tangents[:,cols].tolist()
    det=sum((-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))*
            int(np.prod([compact[i][perm[i]] for i in range(4)]))
            for perm in itertools.permutations(range(4)))%p
    assert det
    print(json.dumps(dict(prime=p,multiplier=order,points=points,nonspecial_chart=e,
                          columns=cols,tangent_minor=compact,determinant=det,
                          full_tangent_additivity_tests=[[0,0],[0,1],[2,3]]),indent=2))

if __name__=='__main__':main()
