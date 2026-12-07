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
def projective_bound(c):
    B=c@c.T%3; p,z=orth(B)
    return len(z),tuple(x[0] for x in p)
def main():
    D=json.load(open("templates-284.json"));tot=Counter();raw=Counter()
    for s in D:
        by=Counter();n=s["ncore"];minimum=5 if s["opposite_shared"]==3 else 6
        for C in delta(s["blocks"],n):
            for negative in range(13,n+1):
                V=C
                if negative==n:
                    V=np.zeros((len(C)+1,n+1),dtype=np.int16);V[:-1,:-1]=C;V[-1,-1]=1
                G=(V[:,:13]@V[:,:13].T-np.outer(V[:,negative],V[:,negative]))%3
                p,r=orth(G);rank=len(p);D0=sum(x[0]==2 for x in p)%2;w=(rank-1)//2 if rank%2 else rank//2-(D0!=rank//2%2);m=len(r)+w
                raw[(rank,w,m)]+=1
                if m>=minimum:by[(rank,w,m)]+=1;tot[(rank,w,m)]+=1
        print(s['id'],minimum,sum(by.values()),dict(by))
    print('effective',dict(tot),'raw',dict(raw))
if __name__=='__main__':main()
