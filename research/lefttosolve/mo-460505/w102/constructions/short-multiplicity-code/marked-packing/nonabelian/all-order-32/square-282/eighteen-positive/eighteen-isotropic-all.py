from pathlib import Path
from collections import Counter
import json
import sys
import numpy as np
def nullspace(matrix):
    a=matrix.copy()%3
    nr,nc=a.shape
    piv=[];r=0
    for j in range(nc):
        options=np.flatnonzero(a[r:,j])
        if not len(options):continue
        o=r+options[0];a[[o,r]]=a[[r,o]]
        a[r]=a[r]*a[r,j]%3
        for i in range(nr):
            if i!=r:a[i]=(a[i]-a[i,j]*a[r])%3
        piv.append(j);r+=1
        if r==nr:break
    free=[i for i in range(nc) if i not in piv]
    z=np.zeros((len(free),nc),dtype=np.int16)
    for i,j in enumerate(free):
        z[i,j]=1;z[i,piv]=-a[:r,j]%3
    return z
def diagonalize(b):
    coords=np.eye(len(b),dtype=np.int16);pos=[];neg=[]
    while len(coords):
        mat=coords@b@coords.T%3
        valid=np.flatnonzero(np.diag(mat))
        if not len(valid):
            nz=np.argwhere(mat!=0)
            if not len(nz):break
            i,j=nz[0];coords[i]=(coords[i]+coords[j])%3;continue
        i=valid[0];c=coords[i].copy();q=mat[i,i];(pos if q==1 else neg).append(c)
        coords=np.delete((coords-np.outer(q*mat[:,i],c))%3,i,axis=0)
    while len(neg)>=2:
        a,b=neg.pop(),neg.pop();pos.extend([(a+b)%3,(a-b)%3])
    return coords,pos,neg
def run(target):
    cases=json.loads(Path('signed-subsystems.json').read_bytes())
    c=Counter();F=open('isotropic-r'+str(target)+'.txt','w')
    for line in open('rank-six-small-gram.tsv' if target==6 else 'rank-seven-small-gram.tsv'):
        i,g,word,*flags=map(int,line.split())
        if g>18-2*target:continue
        B=cases[i]['blocks'];A=np.zeros((len(B),18),dtype=np.int16)
        for j,b in enumerate(B):
            for v in b:A[j,v]=1 if flags[j]>>v&1 else 2
        V=nullspace(A);Q=(V@V.T)%3
        rad,pos,neg=diagonalize(Q)
        rank=len(pos)+len(neg);w=(rank-1)//2 if rank%2 else rank//2-(len(neg)!=rank//2%2)
        d=w+len(rad)
        if d<target or (target==6 and g<=4 and d>=7):continue
        T=np.vstack([rad,*pos,*neg]);H=T@Q@T.T%3
        assert np.array_equal(H,np.diag([0]*len(rad)+[1]*len(pos)+[2]*len(neg)))
        # Skip all systems with an unavoidable dependence on at most three columns.
        lifts=V.T
        if any(not x.any() for x in lifts):continue
        rays={min(tuple(v),tuple((-v)%3)) for v in lifts}
        if len(rays)!=18:continue
        bad=any(min(tuple((x+z*y)%3),tuple((-x-z*y)%3)) in rays for l,x in enumerate(lifts) for y in lifts[l+1:] for z in (1,2))
        if bad:continue
        M=T@V%3
        print(i,word,len(B),rank,len(neg),w,len(rad),d,file=F)
        for row in B:print(*row,file=F)
        for row in M:print(*row,file=F)
        c[(d,rank,len(rad),len(neg))]+=1
    F.close();print(target,c,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
