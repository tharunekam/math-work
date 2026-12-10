#!/usr/bin/env python3
"""Exact modular walk tests; no floating point spectral calculation."""
import itertools as it
import json
import networkx as nx
import numpy as np


def first_relation(P, g, p):
    n = len(g)
    P = P % p
    x, y = np.ones(n, dtype=np.int64), g % p
    basis = {}
    for j in range(n+1):
        v, z, c = x.copy(), y.copy(), np.eye(1,n+1,j,dtype=np.int64)[0]
        for i,(u,w,b) in sorted(basis.items()):
            a = int(v[i]); v = (v-a*u)%p; z = (z-a*w)%p; c = (c-a*b)%p
        nz = np.flatnonzero(v)
        if not len(nz):
            return dict(first_relation_degree=j, coefficients=c[:j+1].tolist(), shifted_residue=z.tolist())
        i=int(nz[0]); a=pow(int(v[i]),-1,p)
        basis[i]=(a*v%p,a*z%p,a*c%p)
        x,y=y,P@x%p
    raise AssertionError('Dimension bound')


def graphlike(A):
    g=A.sum(1);P=A@A.T
    return np.array_equal(P.diagonal(),g) and np.all((P-np.diag(g))<=1)


def controls():
    stats=dict(graphs=0,irregular=0,prime_checks=0,rank_deficient=0)
    for G in nx.graph_atlas_g():
        if not len(G):continue
        A=nx.to_numpy_array(G,dtype=np.int64)
        if not graphlike(A):continue
        g=A.sum(1);P=A@A
        stats['graphs']+=1;stats['irregular']+=int(len(set(g))>1)
        for p in (2,3,5,7):
            r=first_relation(P,g,p)
            assert not any(r['shifted_residue'])
            stats['prime_checks']+=1
            stats['rank_deficient']+=int(r['first_relation_degree']<len(g))
    return stats


def candidate():
    n=23;A=np.zeros((n,n),dtype=np.int64)
    for l,(i,j) in enumerate(it.combinations(range(4),2)):
        x=4+3*l;a=x+1;b=x+2
        for u,v in ((i,a),(a,x),(j,b),(b,x)): A[u,v]=A[v,u]=1
    extra=[(4,7),(7,13),(7,19),(10,13),(10,22),(13,19),(13,22),(16,22)]
    for i,j in extra:A[i,j]=A[j,i]=1
    g=A.sum(1);assert min(g)==2 and max(g)==6 and graphlike(A)
    # Q/2 and H/2 are symmetric orthogonal matrices.
    Q=2*np.eye(n,dtype=np.int64);Q[:4,:4]=1-2*np.eye(4,dtype=np.int64)
    H=2*np.eye(n,dtype=np.int64)
    for S in ([5,6,20,21],[8,9,17,18],[11,12,14,15]):
        H[np.ix_(S,S)]=1-2*np.eye(4,dtype=np.int64)
    assert np.array_equal(Q@Q,4*np.eye(n,dtype=np.int64)) and np.array_equal(H@H,4*np.eye(n,dtype=np.int64))
    assert np.array_equal(Q.sum(1),np.full(n,2)) and np.array_equal(H.sum(1),np.full(n,2))
    assert np.array_equal(Q@g,2*g) and np.array_equal(H@g,2*g)
    R4=Q@A@Q;B4=H@A@Q;P4=Q@A@A@Q
    assert not np.any(B4%4) and not np.any(P4%4)
    B=B4//4;P=P4//4
    assert B.min()==0 and B.max()==1 and np.array_equal(B.sum(0),g) and np.array_equal(B.sum(1),g)
    assert graphlike(B) and graphlike(B.T) and np.array_equal(B.T@B,P)
    assert np.array_equal(R4,R4.T) and not np.any(R4.diagonal()) and np.array_equal(R4@R4,16*P) and np.array_equal(R4.sum(1),4*g)
    v=[np.ones(n,dtype=np.int64),g%2]
    for j in range(2,10):v.append(P@v[-2]%2)
    assert np.array_equal(v[6],v[8]) and not np.array_equal(v[7],v[9])
    r=first_relation(P,g,2)
    assert r['first_relation_degree']==8 and r['coefficients']==[0,0,0,0,0,0,1,0,1] and any(r['shifted_residue'])
    # Disjoint cycles of even degree retain the obstruction.
    for m in range(1,11):
        C=nx.to_numpy_array(nx.cycle_graph(5*m),dtype=np.int64)
        T=np.zeros((n+len(C),n+len(C)),dtype=np.int64);T[:n,:n]=P;T[n:,n:]=C@C
        rr=first_relation(T,np.r_[g,C.sum(1)],2);assert any(rr['shifted_residue'])
    return dict(order=n,degrees=g.tolist(),edges=[list(map(int,x)) for x in zip(*np.nonzero(np.triu(A,1)))],P=P.tolist(),binary_factor=B.tolist(),rational_root_numerator=R4.tolist(),rational_root_denominator=4,first_relation=r,walk_supports=[np.flatnonzero(w).tolist() for w in v],row_masks=[sum(int(a%2)<<j for j,a in enumerate(row)) for row in P],walk_masks=[sum(int(a)<<i for i,a in enumerate(w)) for w in v],cycle_extensions=10)

if __name__=='__main__':
    print(json.dumps(dict(controls=controls(),candidate=candidate()),sort_keys=True,indent=2))
