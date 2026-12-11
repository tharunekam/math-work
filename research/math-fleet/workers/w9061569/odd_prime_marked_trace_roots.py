"""Construct explicit F5 roots for the two marked-trace separating Gram controls."""
import json
from pathlib import Path
import numpy as np
try:
    from odd_prime_marked_trace_audit import rref, null, rank, control
except ImportError:
    from erdos552_marked_trace_audit import rref, null, rank, control


def orthogonal_basis(K, first=()):
    """Nondegenerate subspace with optional given orthogonal nonisotropic columns."""
    p=5
    basis=[]
    for v in first:
        v=np.asarray(v,dtype=np.int64)%p
        assert v@v%p and all(v@u%p==0 for u in basis)
        assert rank(np.column_stack((K,v)),p)==K.shape[1]
        basis.append(v)
    if basis:
        C=np.column_stack(basis)
        K=K@null(C.T@K,p)%p
    while K.shape[1]:
        v=next((u.copy() for u in K.T if u@u%p),None)
        if v is None:
            v=next((K[:,i]+K[:,j] for i in range(K.shape[1]) for j in range(i+1,K.shape[1]) if (K[:,i]+K[:,j])@(K[:,i]+K[:,j])%p),None)
        assert v is not None
        basis.append(v%p)
        K=K@null(v.reshape(1,-1)@K,p)%p
    return np.column_stack(basis)


def root(data, marked):
    p=5
    B=np.array(data['gram'],dtype=np.int64)%p;g=np.array(data['degrees'],dtype=np.int64)%p;n=len(B);I=np.eye(n,dtype=np.int64);v=np.ones(n,dtype=np.int64)
    A=np.zeros_like(B)
    for lam in range(5):
        K=null(B-lam*I,p)
        if not K.shape[1]:continue
        # Orthogonal projector onto the full primary eigenspace.
        E=(I-np.linalg.matrix_power(B-lam*I,4))%p
        if lam in (1,4) and marked and lam==1 and n==20:
            first=(E@(v+g)%p,E@(v-g)%p)
        else:first=()
        C=orthogonal_basis(K,first)
        h=np.diag(C.T@C%p);assert np.all(h)
        assert np.array_equal(C.T@C%p,np.diag(h))
        b=len(h);T=np.zeros((b,b),dtype=np.int64)
        if lam in (1,4):
            mu=1 if lam==1 else 2
            if marked and lam==4: signs=[1]*b
            elif marked and lam==1 and n==20:signs=[1,-1]+[1,-1]
            else:signs=[1]*(b//2)+[-1]*(b-b//2)
            T=np.diag(np.array(signs)*mu)
        elif lam in (2,3):
            assert b%2==0
            for i in range(0,b,2):
                ratio=int(h[i])*pow(int(h[i+1]),-1,p)%p
                x,y=next((x,y) for x in range(p) for y in range(p) if (x*x+ratio*y*y)%p==lam)
                T[i:i+2,i:i+2]=[[x,y],[ratio*y,-x]]
        # C^-1 on its span is H^-1 C^T. The contribution is zero on orthogonal complement.
        A=(A+C@T@np.diag([pow(int(a),-1,p) for a in h])@C.T)%p
    assert np.array_equal(A,A.T) and np.array_equal(A@A%p,B)
    if marked:assert np.array_equal(A@v%p,g) and np.trace(A)%p in (1,2,4)
    else:assert np.trace(A)%p==0
    return dict(matrix=A.tolist(),trace=int(np.trace(A)%p),marks_satisfied=bool(np.array_equal(A@v%p,g)))


def run():
    result={}
    for key,irregular in [('regular',False),('irregular',True)]:
        data=control(irregular)
        result[key]=dict(order=data['order'],unmarked_trace_zero_root=root(data,False),marked_root=root(data,True))
    return result

if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
