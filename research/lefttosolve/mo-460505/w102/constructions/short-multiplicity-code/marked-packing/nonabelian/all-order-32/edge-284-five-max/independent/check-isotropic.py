"""Enumerate ternary isotropic spaces by cliques of canonical rays and test columns."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod
import sys
import numpy as np
D=Path(sys.argv[1])
def rays(n):
    a=np.arange(3**n)[:,None]//np.power(3,np.arange(n))[None,:]%3
    return a.astype('int16')
@lru_cache(None)
def bases(n,neg,w):
    a=rays(n)[1:]; piv=np.argmax(a!=0,axis=1)
    a=a[a[np.arange(len(a)),piv]==1]
    signs=np.array([1]*(n-neg)+[-1]*neg)
    a=a[(((a*signs)*a).sum(axis=1)%3)==0]
    piv=np.argmax(a!=0,axis=1)
    compatible=((a*signs)@a.T)%3==0
    compatible &= (a[:,piv]==0) & ((a[:,piv]==0).T)
    compatible &= np.triu(np.ones_like(compatible),1)
    ax=[int.from_bytes(np.packbits(z,bitorder='little').tobytes(),'little') for z in compatible]
    basis=[]
    for i in range(len(a)):
        if w==1:basis.append([i]);continue
        rem=ax[i]
        while rem:
            b=rem&-rem;rem-=b;j=b.bit_length()-1
            if w==2:basis.append([i,j]);continue
            qs=rem&ax[j]
            while qs:
                b=qs&-qs;qs-=b;basis.append([i,j,b.bit_length()-1])
    expected=(prod(3**k+1 for k in range(1,w+1)) if n==2*w+1 else
              2*prod(3**k+1 for k in range(1,w)) if n==2*w else
              prod(3**k+1 for k in range(2,w+2)))
    assert len(basis)==expected
    return a[np.array(basis)]
@lru_cache(None)
def operations(dim):
    a=rays(dim);p=3**np.arange(dim)
    minus=((-a%3)@p).astype('uint16');rep=np.minimum(np.arange(len(a)),minus).astype('uint16')
    n=len(a);plus=np.empty((n,n),'uint16')
    for x in range(n):plus[x]=rep[(a[x]+a)%3@p]
    return minus,rep,plus
signed=list(map(int,range(16)))
def test(dim,cols,blocks):
    minus,rep,plus=operations(dim);cols=rep[cols]
    if min(cols)==0 or len(set(cols))<17:return 0
    vertex=set(cols)
    for i,j in combinations(cols,2):
        if plus[i,j] in vertex or plus[i,minus[j]] in vertex:return 1
    taken=set()
    for block in blocks:
        secants=set()
        for ix,jx in combinations(block,2):
            i,j=cols[ix],cols[jx]
            secants.update([plus[i,j],plus[i,minus[j]]])
        if not secants.isdisjoint(taken):return 2
        taken|=secants
    return 3
def read_source(r):
    f=iter((D/f'isotropic-r{r}.txt').read_text().splitlines())
    answer={}
    for line in f:
        shape,word,s,n,neg,w,rad,dim=map(int,line.split())
        blocks=[list(map(int,next(f).split())) for _ in range(s)]
        M=np.array([list(map(int,next(f).split())) for _ in range(n+rad)],dtype='int16')
        answer[shape,word]=[blocks,M,n,neg,w,rad,dim]
    return answer
def kernel(A):
    nr,nc=A.shape;a=A.copy()%3; basis=[];piv=[]
    for j in reversed(range(nc)):
        ids=np.flatnonzero(a[len(piv):,j])
        if not len(ids):continue
        i=len(piv);k=i+ids[0];a[[i,k]]=a[[k,i]];a[i]=a[i]*a[i,j]%3
        c=a[:,j].copy();c[i]=0;a=(a-np.outer(c,a[i]))%3;piv.append(j)
        if len(piv)==nr:break
    free=sorted(set(range(nc))-set(piv))
    G=np.zeros((len(free),nc),'int16')
    G[:,free]=np.eye(len(free),dtype='int16');G[:,piv]=-a[:len(piv),free].T%3
    assert not np.any(G@A.T%3)
    return G
def form(Q):
    disc,rank=1,0
    while len(Q):
        di=np.flatnonzero(np.diag(Q))
        if not len(di):
            nz=np.argwhere(Q)
            if not len(nz):break
            i,j=nz[-1];Q[i]=(Q[i]+Q[j])%3;Q[:,i]=(Q[:,i]+Q[:,j])%3;continue
        i=di[-1];v=int(Q[i,i]);disc=disc*v%3;rank+=1
        idx=[k for k in range(len(Q)) if k!=i]
        Q=(Q[np.ix_(idx,idx)]-v*np.outer(Q[idx,i],Q[i,idx]))%3
    w=(rank-1)//2 if rank%2 else rank//2-int(disc!=(2**(rank//2))%3)
    return rank,w
def resolve_core():
    import json
    templates=json.loads((D/'five-max-284-reduced.json').read_bytes())
    expected=read_source(6);records=0;accepted=set();metric=np.array([1]*16+[-1],dtype='int16')
    for line in (D/'five-max-284-signed-core.tsv').read_text().splitlines():
        ix,gram,word,*p=list(map(int,line.split()));b=templates[ix]['blocks']
        A=np.zeros((len(b),17),'int16')
        for j,row in enumerate(b):
            for k in row:A[j,k]=1 if p[j]>>k&1 else 2
        G=kernel(A);rank,w=form((G*metric)@G.T%3)
        records+=1
        if len(G)-rank+w<6:continue
        # A relation supported on at most 3 columns persists on every projection.
        sets={};original=G.T.tolist()
        for k,z in enumerate(original):
            z=tuple(z);sets[min(z,tuple(-v%3 for v in z))]=k
        if len(sets)<17 or (0,)*len(G) in sets:continue
        if any(tuple((x+s*y)%3) in sets for i,x in enumerate(G.T) for y in G.T[:i] for s in [1,-1]) or any(tuple((-x+s*y)%3) in sets for i,x in enumerate(G.T) for y in G.T[:i] for s in [1,-1]):continue
        accepted.add((ix,word));blocks,M,n,neg,sw,rad,dm=expected[ix,word]
        assert blocks==b and w==sw and rank==n and len(G)==len(M)==rad+n and dm==rad+w
        assert not np.any(M@A.T%3) and kernel(M).shape[0]==17-len(M)
        assert np.array_equal((M*metric)@M.T%3,np.diag([0]*rad+[1]*(n-neg)+[2]*neg))
    assert set(expected)==accepted
    print('independent complete reduced-signed basis check',records,len(accepted),flush=True)
def run(r):
    count=Counter();witnesses=[]
    src=read_source(r)
    for (model,word),(block,M,n,neg,w,rad,d) in src.items():
        fixed=(3**np.arange(rad))@M[:rad]
        cubes=(bases(n,neg,w)@M[rad:]%3)
        models=fixed+(3**np.arange(rad,rad+w))@cubes
        for x in models:
            status=test(d,x,block);count[status]+=1
            if status==2:witnesses.append([model,word,*map(int,x)])
    assert set(count)<={0,1,2}
    print('rank',r,'signed systems',len(src),'degeneracies',dict(sorted(count.items())),flush=True)
    return count
resolve_core()
assert run(6)=={0:86656,1:10860,2:24}
run(7)
