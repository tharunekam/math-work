"""Certify rational block irreducibility by ruling out every possible factor degree.

For d>2 use the reflection-even half of the primitive-rotation-order-d subspace.
The odd half is isomorphic via R-R^-1. All projections here have integral entries.
"""
import json
from functools import cache
from pathlib import Path

import numpy as np
import scipy.linalg
import sympy as sp
from n5_blocks import arcs, perm, cycle_half, transform_matching

HERE=Path(__file__).parent
def build():
    diagrams=list(map(perm,arcs(0,12)))
    assert len(diagrams)==132
    indices={v:i for i,v in enumerate(diagrams)}
    eye=np.eye(132,dtype=np.int64)
    R=eye[:,[indices[transform_matching(u,lambda i:(i+1)%12)] for u in diagrams]]
    S=eye[:,[indices[transform_matching(u,lambda i:(-i)%12)] for u in diagrams]]
    powers=[np.linalg.matrix_power(R,i) for i in range(12)]
    matrices={}
    for i,u in enumerate(diagrams):
        for j,v in enumerate(diagrams):
            part=cycle_half(u,v)
            if part not in matrices:matrices[part]=np.zeros_like(eye)
            matrices[part][i,j]=1
    assert all(np.array_equal(R@A,A@R) and np.array_equal(S@A,A@S) for A in matrices.values())
    blocks={}
    for d in sp.divisors(12):
        # Ramanujan sum gives 12 times the rational primitive-order projector.
        weights=[sum(int(k*sp.mobius(d//k)) for k in sp.divisors(sp.gcd(d,j))) for j in range(12)]
        T=sum(w*Rj for w,Rj in zip(weights,powers))
        for s in ([1,-1] if d<=2 else [1]):
            P=(eye+s*S)@T
            size=np.trace(P)//24
            assert np.array_equal(P@P,24*P) and np.trace(P)==size*24
            if size:
                cs=scipy.linalg.qr(P,pivoting=True,mode='economic')[2][:size]
                B=P[:,cs]
                rs=scipy.linalg.qr(B.T,pivoting=True,mode='economic')[2][:size]
                blocks[f'{d}:{s}']=(B,rs)
    assert sum(B.shape[1]*(1 if int(k.split(':')[0])<3 else 2) for k,(B,r) in blocks.items())==132
    return matrices,blocks

def inverse_mod(A,p):
    n=len(A)
    t=np.concatenate([A.copy()%p,np.eye(n,dtype=np.int64)],axis=1)
    for i in range(n):
        nz=np.flatnonzero(t[i:,i])
        if not len(nz):raise ValueError('bad prime')
        j=i+nz[0];t[[i,j]]=t[[j,i]]
        t[i]=t[i]*pow(int(t[i,i]),-1,p)%p
        v=t[:,i].copy();v[i]=0
        t=(t-v[:,None]*t[i])%p
    return t[:,n:]

def det_batch(A,p):
    B=A.copy()%p
    N,n,_=B.shape
    vals=np.ones(N,dtype=np.int64)
    for i in range(n):
        js=np.argmax(B[:,i:,i]!=0,axis=1)+i
        rows=np.arange(N)
        vals *= np.where(i==js,1,-1)
        B[rows,i,:],B[rows,js,:]=B[rows,js,:].copy(),B[rows,i,:].copy()
        piv=B[:,i,i]
        vals=vals*piv%p
        inv=np.array([pow(int(v),-1,p) if v else 0 for v in piv])
        f=B[:,i+1:,i]*inv[:,None]%p
        B[:,i+1:,i+1:]=(B[:,i+1:,i+1:]-f[:,:,None]*B[:,None,i,i+1:])%p
    return vals%p

def interpolate(vals,p):
    diffs=vals.copy();ans=np.zeros(len(vals),dtype=np.int64)
    bas=np.array([1],dtype=np.int64);invfac=1
    for j in range(len(vals)):
        ans[:len(bas)]=(ans[:len(bas)]+diffs[0]*invfac*bas)%p
        diffs=np.diff(diffs)%p
        bas=(np.r_[0,bas]-j*np.r_[bas,0])%p
        invfac=invfac*pow(j+1,-1,p)%p
    return ans.tolist()

def screen(max_rounds=16):
    matrices,blocks=build()
    print({k:B.shape[1] for k,(B,rs) in blocks.items()},flush=True)
    x=sp.symbols('x')
    cert={}
    for k,(B,rs) in blocks.items():
        n=B.shape[1];deg=6*n
        poss=set(range(1,deg//2+1))
        cert[k]={'block_dimension':n,'tests':[]}
        for round_ix in range(max_rounds):
            p=int(sp.nextprime(200+9*round_ix))
            I=inverse_mod(B[rs],p)
            ph=[0,0,*np.random.default_rng(931+round_ix).integers(1,p,size=5).tolist()]
            C=np.zeros((7,n,n),dtype=np.int64)
            for part,A in matrices.items():
                a=part.count(1)
                c=1
                for t in part:
                    if t>1:c=c*ph[t]%p
                # A preserves im(P); B[rs,:] is invertible modulo this p.
                M=I@(A[rs]@B)%p
                assert np.array_equal(B@M%p,A@B%p)
                C[a]=(C[a]+c*M)%p
            vals=np.arange(deg+1,dtype=np.int64)
            mats=np.zeros((len(vals),n,n),dtype=np.int64)
            for cmat in C[::-1]:mats=(mats*vals[:,None,None]+cmat)%p
            coeffs=interpolate(det_batch(mats,p),p)
            assert coeffs[-1]==1
            f=sp.Poly.from_list(coeffs[::-1],x,modulus=p)
            fac=f.factor_list()[1]
            degrees=sorted(h.degree() for h,m in fac for _ in range(m))
            subset={0}
            for t in degrees:subset|={a+t for a in subset}
            prev=poss;poss=poss&subset
            if poss!=prev:
                cert[k]['tests'].append(dict(p=p,p2_through_p6=ph[2:],factor_degrees=degrees))
            print(k,round_ix,p,degrees,sorted(poss),flush=True)
            if not poss:break
        cert[k]['remaining_proper_degrees']=sorted(poss)
        (HERE/'n6-modular-screens.json').write_text(json.dumps(cert,indent=2)+'\n')
if __name__=='__main__':screen()
