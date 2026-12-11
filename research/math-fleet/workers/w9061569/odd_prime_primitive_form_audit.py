"""Exact mod-5 primitive form tests; prescribed leaves are not graph witnesses."""
import json, math, random
import numpy as np
import networkx as nx
P = 5

def rref(A):
    A=np.array(A,dtype=np.int64).copy()%P
    m,n=A.shape; piv=[]
    for c in range(n):
        ix=np.flatnonzero(A[len(piv):,c])
        if not len(ix): continue
        r=len(piv); i=r+ix[0]; A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,P)%P
        z=A[:,c].copy(); z[r]=0
        A=(A-z[:,None]*A[r])%P
        piv.append(c)
        if len(piv)==m: break
    return A,piv

def null(A):
    M,piv=rref(A); n=M.shape[1]; free=[i for i in range(n) if i not in piv]
    K=np.zeros((n,len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    K[piv,:]=-M[:len(piv),free]%P
    assert not np.any(A@K%P)
    return K

def squareclass(A):
    # Symmetric elimination by congruence, recording nonzero diagonal pivots.
    A=np.array(A,dtype=np.int64).copy()%P; d=1; rank=0
    assert np.array_equal(A,A.T)
    while len(A) and np.any(A):
        diag=np.flatnonzero(np.diag(A))
        if not len(diag):
            i,j=np.argwhere(A!=0)[0]; A[i,:]=(A[i,:]+A[j,:])%P; A[:,i]=(A[:,i]+A[:,j])%P
            diag=np.flatnonzero(np.diag(A)); assert len(diag)
        i=int(diag[0]); A[[0,i],:]=A[[i,0],:]; A[:,[0,i]]=A[:,[i,0]]
        x=int(A[0,0]); d=d*x%P; rank+=1
        A=(A[1:,1:]-pow(x,-1,P)*np.outer(A[1:,0],A[0,1:]))%P
    return rank,d

def primitive(B):
    # Generalized zero eigenspace K=ker B^5 (stable here), then B^4 form.
    B=B%P; B2=B@B%P; B3=B2@B%P; B4=B3@B%P; B5=B4@B%P; K=null(B5)
    assert not np.any(B5@B@K%P)
    assert len(rref(B5@B%P)[1])==len(rref(B5)[1])
    dims=[B.shape[0]-len(rref(C)[1]) for C in [B,B2,B3,B4,B5]]
    blocks4=2*dims[3]-dims[2]-dims[4]
    blocks5=dims[4]-dims[3]
    rank,d=squareclass(K.T@B4@K%P)
    assert rank==blocks5
    return dict(kernel_dims=dims,blocks4=blocks4,blocks5=blocks5,form_det_mod5=d,form_det_square=d in (1,4))

def construct(s,c,seed):
    N=15*11**s; k=math.isqrt(N)-c-1; k-=k%2
    assert k>=2 and (k+c+1)**2<=N<(k+c+3)**2
    t=N-1-k*(k-1); b=t//2; assert 2*b==t
    pools=[[] for _ in range(8)]
    for x in range(1,(N+1)//2): pools[min(x%15,-x%15)].append(x)
    K=(N-1)//2; counts=[b*len(q)//K for q in pools]
    for i in range(b-sum(counts)): counts[i]+=1
    Z=(0,3,6); W=(1,2,4,5,7)
    n0=sum(counts[i] for i in Z); residue=((k-1+b-3*n0)*2)%5
    moves=sorted((residue,residue-5),key=abs)
    for move in moves:
        dst,src=(Z,W) if move>=0 else (W,Z)
        if sum(len(pools[i])-counts[i] for i in dst)>=abs(move) and sum(counts[i] for i in src)>=abs(move):break
    else:raise AssertionError("no residue transfer")
    for _ in range(abs(move)):
        i=next(i for i in dst if counts[i]<len(pools[i]));j=next(j for j in src if counts[j]>0)
        counts[i]+=1;counts[j]-=1
    def deriv():return sum(n*r*(0 if r%3==0 else 1 if r%3==1 else -1) for r,n in enumerate(counts))%5
    if deriv()==0:
        d=lambda r:r*(1 if r%3==1 else -1)%5
        i,j=next((i,j) for i in W for j in W if counts[i]<len(pools[i]) and counts[j]>0 and d(i)!=d(j))
        counts[i]+=1;counts[j]-=1
    assert deriv()!=0 and (3*sum(counts[i] for i in (0,3,6))-b-k+1)%5==0
    assert sum(counts)==b and all(0<=n<=len(q) for n,q in zip(counts,pools))
    rng=random.Random(seed); G=[]
    for n,q in zip(counts,pools): G+=rng.sample(q,n)
    mask=np.zeros(N,dtype=np.int64);mask[G]=1;mask[[-x for x in G]]=1
    assert int(mask.sum())==t
    return N,k,t,counts,mask,deriv()

def run():
    results=[]
    for c in range(3):
        N,k,t,counts,mask,deriv=construct(1,c,173+c)
        ix=np.arange(N);L=mask[(ix[:,None]-ix)%N]
        B=(k-1)*np.eye(N,dtype=np.int64)+np.ones((N,N),dtype=np.int64)-L
        assert np.all(B.diagonal()==k) and np.all(B.sum(axis=1)==k*k)
        res=primitive(B);assert res['blocks4']==0 and res['blocks5']%2==0 and not res['form_det_square']
        results.append(dict(N=N,k=k,t=t,c=c,counts=counts,derivative=deriv,**res))
    # Check scalable residue construction for larger parameters without dense matrices.
    large=0; numerical_spectral_controls=[]
    for s in range(2,5):
        for c in range(8):
            N,k,t,counts,mask,deriv=construct(s,c,91+c)
            vals=np.fft.fft(mask).real[1:]
            if np.max(np.abs(vals))<=2*k/3-1: numerical_spectral_controls.append(dict(N=N,k=k,c=c,max_abs=round(float(np.max(np.abs(vals))),6)))
            large+=1
    # Explicit symmetric nilpotent root: transform a Jordan block using a hyperbolic basis.
    n=10;S=np.zeros((n,n),dtype=np.int64);Sinv=S.copy()
    for i in range(5):
        S[2*i:2*i+2,i]=[1,2];S[2*i:2*i+2,n-1-i]=[3,4]
    J=np.fliplr(np.eye(n,dtype=np.int64));assert np.array_equal(S.T@S%P,J)
    Sinv=J@S.T%P
    T=np.diag(np.ones(n-1,dtype=np.int64),1);A=S@T@Sinv%P
    assert np.array_equal(A,A.T)
    positive=primitive(A@A%P);assert positive['blocks4']==0 and positive['blocks5']==2 and positive['form_det_square']
    # Genuine hollow graph positive controls, including irregular degrees.
    atlas=0; nontrivial=0
    for g in nx.graph_atlas_g():
        if not g:continue
        A=nx.to_numpy_array(g,dtype=np.int64);B=A@A
        if np.max(B-np.diag(np.diag(B)))>1:continue
        # The graph has <10 vertices: zero Jordan index of B is <=4.
        r=primitive(B);atlas+=1
        if r['blocks4']==0:
            assert r['form_det_square'];nontrivial+=r['blocks5']>0
    # Primitive plane invariant under an order-three shift: all invariant nondegenerate forms anisotropic.
    plane=0
    for a in range(5):
        for b in range(5):
            for d in range(5):
                G=np.array([[a,b],[b,d]]);Q=np.array([[0,-1],[1,-1]])
                if np.array_equal(Q.T@G@Q%P,G) and (a*d-b*b)%P:
                    assert (a*d-b*b)%P in (2,3)
                    for x in range(5):
                        for y in range(5):
                            assert (x==y==0) or (a*x*x+2*b*x*y+d*y*y)%5!=0
                    plane+=1
    return dict(exact_prescribed_candidates=results,larger_residue_controls=large,numerical_fft_controls=numerical_spectral_controls,symmetric_root_positive=positive,genuine_graph_controls=atlas,nonzero_top_actual_controls=nontrivial,invariant_plane_checks=plane)
if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
