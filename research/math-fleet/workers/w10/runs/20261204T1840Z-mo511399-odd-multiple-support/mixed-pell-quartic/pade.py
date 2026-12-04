"""Residue-field Taylor constraints for regular inputs on the Pell conic."""
import json
import sys
from math import comb
import numpy as np


def matrix_case(d, alpha, scalar, p=43):
    n=d+2
    assert pow(27,(p-1)//2,p)==p-1
    zero=(0,0)
    one=(1,0)
    def add(x,y):
        return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    def neg(x):
        return ((-x[0])%p,(-x[1])%p)
    def mul(x,y):
        return ((x[0]*y[0]+27*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def inv(x):
        v=pow((x[0]*x[0]-27*x[1]*x[1])%p,-1,p)
        return (x[0]*v%p,-x[1]*v%p)
    def sc(x,k):
        return (x[0]*k%p,x[1]*k%p)
    def plus(S,T):
        return [add(x,y) for x,y in zip(S,T)]
    def times(S,T):
        out=[zero]*n
        for i,x in enumerate(S):
            if x!=zero:
                for j,y in enumerate(T[:n-i]):
                    out[i+j]=add(out[i+j],mul(x,y))
        return out
    def cs(k):
        return [(k%p,0)]+[zero]*(n-1)
    def reciprocal(S):
        I=[inv(S[0])]
        for k in range(1,n):
            v=zero
            for i in range(1,k+1):
                v=add(v,mul(S[i],I[k-i]))
            I.append(mul(neg(v),I[0]))
        return I
    def square_root(S,initial):
        out=[initial]
        assert mul(initial,initial)==S[0]
        f=inv(sc(initial,2))
        for k in range(1,n):
            t=S[k]
            for i in range(1,k):
                t=add(t,neg(mul(out[i],out[k-i])))
            out.append(mul(t,f))
        assert times(out,out)==S
        return out
    u=[(0,1),one]+[zero]*(n-2)
    u2=times(u,u)
    h=plus(u2,cs(-27))
    h2=times(h,h)
    frac=times(h2,reciprocal(times(cs(4),u2)))
    A=plus(h2,times(cs(12),u2))
    frac=[neg(x) for x in frac]
    V1=times(plus(cs(1),frac),cs(pow(scalar,-1,p)))
    V3=times(plus(cs(9),frac),cs(pow(scalar,-1,p)))
    if alpha:
        V3=times(V3,A)
    w=one if scalar==1 else (0,pow(9,-1,p))
    S1=square_root(V1,w)
    S3=square_root(V3,sc(w,3*18**alpha))
    mon=[cs(1)]
    for _ in range(n):
        mon.append(times(mon[-1],u))
    m=n-2*alpha
    degs=[m,m,n]
    col=sum(k+1 for k in degs)
    M=np.zeros((4*n,col),dtype=np.int64)
    def emit(offset,j,S):
        for i,(a,b) in enumerate(S):
            M[offset+2*i,j]=a
            M[offset+2*i+1,j]=b
    for j in range(m+1):
        emit(0,j,[neg(x) for x in times(mon[j],S1)])
        emit(2*n,j,[neg(x) for x in times(mon[j],S3)])
        emit(0,m+1+j,mon[j])
    for j in range(n+1):
        emit(2*n,2*m+2+j,mon[j])
    return M,degs


def kernel(M,p):
    A=M.copy()
    pivots=[]
    r=0
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[r:,j])
        if len(nz)==0:
            continue
        i=r+int(nz[0])
        A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
        coeff=A[:,j].copy()
        coeff[r]=0
        A=(A-coeff[:,None]*A[r])%p
        pivots.append(j)
        r+=1
        if r==A.shape[0]:
            break
    basis=[]
    for c in range(A.shape[1]):
        if c not in pivots:
            v=[0]*A.shape[1]
            v[c]=1
            for i,j in enumerate(pivots):
                v[j]=(-int(A[i,c]))%p
            basis.append(v)
    return basis


def run(maxdeg,p):
    out=[]
    for d in range(0,maxdeg+1,2):
        for alpha in range(2):
            for scalar in [1,3]:
                M,degs=matrix_case(d,alpha,scalar,p)
                K=kernel(M,p)
                out.append(dict(d=d,alpha=alpha,scalar=scalar,columns=M.shape[1],
                                nullity=len(K),degrees=degs,kernel=K))
    return dict(prime=p,rows=out)


if __name__=='__main__':
    print(json.dumps(run(int(sys.argv[1]),int(sys.argv[2]))))
