"""Multi-level primitive-form audit using exact congruence elimination over F5."""
import json
import numpy as np
import networkx as nx
from odd_prime_primitive_form_audit import construct, null, squareclass, rref

def forms(B):
    B=B%5; n=len(B); powers=[np.eye(n,dtype=np.int64)]
    dims=[0]
    for j in range(1,n+2):
        powers.append(powers[-1]@B%5)
        dims.append(n-len(rref(powers[-1])[1]))
        if dims[-1]==dims[-2]:break
    out=[]
    for j in range(1,len(dims)-1):
        K=null(powers[j]); rank,det=squareclass(K.T@powers[j-1]@K%5)
        assert rank==2*dims[j]-dims[j-1]-dims[j+1]
        out.append(dict(j=j,blocks=rank,det=det))
    return out

def violations(F):
    tails=[];d=1;m=0
    for i in range(len(F)-1,-1,-1):
        z=F[i];d=d*z['det']%5;m+=z['blocks']
        if i and min(z['blocks'],F[i-1]['blocks'])<=1 and m%2==0 and d not in (1,4):tails.append(z['j'])
    return sorted(tails)

def root_block(n):
    S=np.zeros((n,n),dtype=np.int64)
    for i in range(n//2):
        S[2*i:2*i+2,i]=[1,2];S[2*i:2*i+2,n-1-i]=[3,4]
    J=np.fliplr(np.eye(n,dtype=np.int64));assert np.array_equal(S.T@S%5,J)
    A=S@np.diag(np.ones(n-1,dtype=np.int64),1)@J@S.T%5
    assert np.array_equal(A,A.T)
    return A

def run():
    N,k,t,counts,mask,deriv=construct(1,2,175)
    ix=np.arange(N);B=(k-1)*np.eye(N,dtype=np.int64)+np.ones((N,N),dtype=np.int64)-mask[(ix[:,None]-ix)%N]
    B2=np.zeros((N+14,N+14),dtype=np.int64);B2[:N,:N]=B;A=root_block(14);B2[N:,N:]=A@A%5
    F=forms(B2);bad=violations(F)
    assert F[-1]['blocks']==2 and F[-1]['det'] in (1,4) and 5 in bad and 7 not in bad
    actual=nontrivial=checks=0
    for g in nx.graph_atlas_g():
        if not g:continue
        A=nx.to_numpy_array(g,dtype=np.int64);B=A@A
        if np.max(B-np.diag(np.diag(B)))>1:continue
        f=forms(B);assert not violations(f);actual+=1
        nontrivial+=bool(f);checks+=len(f)
    positive=[]
    for n in [2,4,6,8,10,12,14,16,18,20]:
        A=root_block(n);f=forms(A@A%5);assert not violations(f);positive.append(f)
    return dict(internal_gap_control=F,violating_tail_indices=bad,genuine_graph_controls=actual,nontrivial_actual=nontrivial,actual_primitive_checks=checks,symmetric_root_controls=len(positive))
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
