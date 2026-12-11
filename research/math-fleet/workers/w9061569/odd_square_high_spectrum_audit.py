#!/usr/bin/env python3
"""Exact high-row controls from projective polarity matrices.
Loops are allowed in these partial controls, not in the graph theorem.
"""
import json, random
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
rng=random.Random(55223)
counts={'controls':0,'nonzero_loop_controls':0,'row_identity_vectors':0,'exact_nullity_checks':0,'exact_characteristic_checks':0,'max_nullity':0}
per={}
def rank(A): return DomainMatrix.from_Matrix(sp.Matrix(A.tolist())).rank()
def det3(a):
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
        -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
        +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
for D in (3,5,7,11):
    pts=[(1,x,y) for x in range(D) for y in range(D)]+[(0,1,y) for y in range(D)]+[(0,0,1)]
    N=len(pts); loc={x:i for i,x in enumerate(pts)}; P=np.array(pts,dtype=np.int64)
    B=(P@P.T%D==0).astype(np.int64)
    assert np.array_equal(B@B,D*np.eye(N,dtype=np.int64)+np.ones((N,N),dtype=np.int64))
    oval=[(1,t,t*t%D) for t in range(D)]+[(0,0,1)]
    seen=set(); accepted=0
    for trial in range(40000):
        a=[[rng.randrange(D) for _ in range(3)] for _ in range(3)]
        if det3(a)%D==0: continue
        idx=[]
        for v in oval:
            w=[sum(v[i]*a[i][j] for i in range(3))%D for j in range(3)]
            inv=pow(next(x for x in w if x),-1,D); idx.append(loc[tuple(x*inv%D for x in w)])
        idx=tuple(sorted(idx))
        if idx in seen: continue
        seen.add(idx)
        ks=B[:,idx].sum(axis=1)
        if not all(ks[i]==2 for i in idx): continue
        H=np.where(ks==0)[0]; M=np.where(ks==1)[0]; C=sorted(set(np.where(ks==2)[0])-set(idx))
        assert len(H)==D*(D-1)//2 and len(M)==D+1 and len(C)==len(H)-1
        T=B[np.ix_(H,H)]; X=B[np.ix_(H,C)]; Y=B[np.ix_(H,M)]
        # Relabel new vertices by their unique old M neighbor.
        K=B[np.ix_(M,idx)]; assert np.all(K.sum(axis=0)==1) and np.all(K.sum(axis=1)==1)
        perm=[idx[int(np.argmax(row))] for row in K]
        R=B[np.ix_(perm,C)]
        if not np.array_equal(T.sum(axis=1),X.sum(axis=1)): continue
        assert np.all(R.sum(axis=0)==2)
        assert np.array_equal(Y+X@R.T,np.ones(Y.shape,dtype=np.int64))
        assert np.array_equal(T@T+Y@Y.T+X@X.T,D*np.eye(len(H),dtype=np.int64)+np.ones((len(H),len(H)),dtype=np.int64))
        for _ in range(20):
            u=np.array([rng.randrange(-7,8) for _ in H],dtype=np.int64)
            sig=int(sum(u)); tu=T@u; xu=X.T@u; yu=Y.T@u
            assert int(sum(yu))==(D+1)*sig-2*int(sum(tu))
            assert int(yu@yu)+int(xu@xu)==D*int(u@u)+sig*sig-int(tu@tu)
            counts['row_identity_vectors']+=1
        n=len(C)-rank(X); assert n>=0
        # Exact multiplicity over Q via the kernel of T^2-DI, without numerical eigenvalues.
        sd=T@T-D*np.eye(len(H),dtype=np.int64)
        mult2=len(H)-rank(sd)
        assert mult2==2*((n+1)//2)
        counts['exact_nullity_checks']+=1
        counts['max_nullity']=max(counts['max_nullity'],n)
        if len(H)<=21:
            t=sp.Symbol('t'); cp=sp.Matrix(T.tolist()).charpoly(t).as_poly(); fac=sp.Poly(t*t-D,t); mult=0
            while cp.rem(fac).is_zero: cp=cp.exquo(fac); mult+=1
            assert mult==(n+1)//2
            counts['exact_characteristic_checks']+=1
        counts['nonzero_loop_controls']+=int(np.trace(B[np.ix_(list(H)+list(M)+list(C),list(H)+list(M)+list(C))])>0)
        counts['controls']+=1; accepted+=1
        if accepted==12: break
    assert accepted>0
    per[str(D)]=accepted
print(json.dumps({'all_checks_passed':True,'counts':counts,'orders':per,'scope':'Exact polarity block controls with possible old loops; no full saturated high-mean graph or positive-nullity control.'},indent=2))
