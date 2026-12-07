import json,itertools
from collections import Counter
import numpy as np
def gauss(A):
    A=np.array(A,dtype=np.int16)%3; n,p=A.shape;r=0; piv=[]
    for j in range(p):
        idx=np.nonzero(A[r:,j])[0]
        if not len(idx):continue
        k=r+idx[0];A[[k,r]]=A[[r,k]];A[r]=A[r]*A[r,j]%3
        for a in range(n):
            if a!=r and A[a,j]:A[a]=(A[a]-A[a,j]*A[r])%3
        piv.append(j);r+=1
        if r==n:break
    return A,piv
def delta(B,n):
    par=list(range(n+6))
    def root(i):
        while par[i]!=i:i=par[i]
        return i
    flags=[]
    for j,b in enumerate(B):
        for i in b:
            a,z=root(i),root(n+j);flags.append(a==z)
            if a!=z:par[z]=a
    for sg in itertools.product([1,2],repeat=sum(flags)):
        x=iter(sg);a=np.zeros((6,n),dtype=int)
        for k in range(24):a[k//4,B[k//4][k%4]]=next(x) if flags[k] else 1
        mat,piv=gauss(a);free=[j for j in range(n) if j not in piv]
        C=np.zeros((len(free),n),dtype=np.int16)
        for j,k in enumerate(free):C[j,k]=1;C[j,piv]=(-mat[:,k])%3
        yield C
def orth(B):
    d=len(B);coords=np.eye(d,dtype=np.int16);parts=[]
    while len(coords):
        M=coords@B@coords.T%3
        diag=np.nonzero(np.diag(M))[0]
        if not len(diag):
            rr=np.argwhere(M>0)
            if not len(rr):break
            i,j=rr[0];coords[i]=(coords[i]+coords[j])%3;continue
        i=diag[0];v=coords[i].copy();aa=M[i,i];parts.append((int(aa),v))
        coords=np.delete((coords-(M[:,i]*aa)[:,None]*v)%3,i,axis=0)
    return parts,coords
