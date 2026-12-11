"""Exact F5 marked primitive capacity. Dependencies: prior primitive audits."""
import json
import numpy as np
import networkx as nx
try:
    from odd_prime_primitive_form_audit import null,rref
except ImportError:
    from erdos552_primitive_form_audit import null,rref
from erdos552_primitive_tail_audit import forms,root_block

def bit(d):
    assert d % 5 != 0
    return int(d % 5 in (2,3))

def budgets(b,d):
    p=q=0
    a=[0]*(len(b)+1)
    for j in reversed(range(len(b))):
        p ^= b[j]%2
        q ^= d[j]
        a[j]=1 if p else 2*q
    return a

def rank(M): return len(rref(M)[1])

def check(B,v,w):
    B=B%5; v=v.reshape(-1,1)%5;w=w.reshape(-1,1)%5;n=len(B)
    F=[];G=[];x=v;y=w
    for _ in range(n):
        F.extend((x,y)); G.extend((y,B@x%5));x=B@x%5;y=B@y%5
    F=np.hstack(F);G=np.hstack(G)
    assert rank(np.vstack((F,G)))==rank(F)
    assert np.array_equal(F.T@G%5,G.T@F%5)
    assert np.array_equal(G.T@G%5,F.T@B@F%5)
    f=forms(B);b=[z['blocks'] for z in f];a=budgets(b,[bit(z['det']) for z in f]);P=np.eye(n,dtype=np.int64);out=[]
    for j in range(1,len(b)+1):
        Q=P@B%5;K=null(Q);N=null(Q@F%5)
        m=rank(K.T@P@G@N%5)
        out.append(dict(j=j,b=b[j-1],a=a[j-1],a_next=a[j],marked_rank=m,required=2*m+a[j-1]+a[j]))
        P=Q
    return out

def run():
    n=8;S=np.zeros((n,n),dtype=np.int64);J=S.copy();H=S.copy();row=0;col=0
    for j in (1,2,2,3):
        J[col:col+j,col:col+j]=np.diag(np.ones(j-1,dtype=np.int64),1)
        H[col:col+j,col:col+j]=np.fliplr(np.eye(j,dtype=np.int64))
        for i in range(j//2):
            S[row:row+2,col+i]=[1,2];S[row:row+2,col+j-1-i]=[3,4];row+=2
        if j%2:S[row,col+j//2]=1;row+=1
        col+=j
    assert np.array_equal(S.T@S%5,H)
    B=S@J@H@S.T%5
    R=np.zeros_like(J)
    for i,j in [(0,2),(1,0),(4,7),(6,4),(3,6),(5,3)]:R[i,j]=1
    A=S@R@H@S.T%5
    assert np.array_equal(A,A.T) and np.array_equal(A@A%5,B)
    v=S[:,2];w=(S[:,2]+2*S[:,4]+3*S[:,1])%5
    data=check(B,v,w);assert data[1]['b']==2 and data[1]['required']==4
    actual=irregular=primitive=positive=0
    for g in nx.graph_atlas_g():
        if not g:continue
        A=nx.to_numpy_array(g,dtype=np.int64);B0=A@A
        if np.max(B0-np.diag(np.diag(B0)))>1:continue
        v0=np.ones(len(A),dtype=np.int64);w0=A@v0
        res=check(B0,v0,w0);assert all(z['required']<=z['b'] for z in res)
        actual+=1;irregular+=len(set(w0))>1;primitive+=len(res);positive+=sum(z['marked_rank']>0 for z in res)
    controls=0;positive_synthetic=0
    for n in range(2,22,2):
        A=root_block(n);B0=A@A%5
        for v0 in np.eye(n,dtype=np.int64):
            res=check(B0,v0,A@v0);assert all(z['required']<=z['b'] for z in res);controls+=1;positive_synthetic+=sum(z['marked_rank']>0 for z in res)
    return dict(genuine_graphs=actual,irregular_graphs=irregular,primitive_checks=primitive,positive_graph_marked_ranks=positive,synthetic_controls=controls,positive_synthetic_ranks=positive_synthetic,separation=dict(B=B.tolist(),v=v.tolist(),w=w.tolist(),unmarked_root=(S@R@H@S.T%5).tolist(),profile=data))
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
