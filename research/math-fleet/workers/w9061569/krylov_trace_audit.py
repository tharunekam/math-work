#!/usr/bin/env python3
"""Exact G21 certificates. Requires numpy, sympy, networkx.
The searches are not needed to replay the fixed examples. All verdicts use
integer/rational arithmetic; no numerical spectral decomposition is used.
"""
from collections import Counter
from itertools import combinations, product
import json
import networkx as nx
import numpy as np
import sympy as sp


def matrix(rows):
    return np.array([[int(x) for x in row] for row in rows], dtype=np.int64)


def integral(M):
    return sp.Matrix([[int(x) for x in row] for row in M])


def det(M):
    return int(integral(M).det(method='bareiss'))


def gram(B, require_symmetric=False):
    n=len(B)
    assert np.all((B==0)|(B==1))
    if require_symmetric: assert np.array_equal(B,B.T)
    P,T=B.T@B,B@B.T
    g=B.sum(axis=0)
    assert np.array_equal(np.diag(P),g)
    for F in (P,T): assert np.all(F-np.diag(np.diag(F))<=1)
    L=np.diag(g-1)+np.ones((n,n),dtype=np.int64)-P
    assert np.all(np.diag(L)==0) and np.all((L==0)|(L==1))
    return P,g,L


def energy_four(n):
    # Exactly one representative of each sign pair: smallest support positive.
    Z=[]
    for a,b,c,d in combinations(range(n),4):
        for v in (b,c,d):
            z=np.zeros(n,dtype=np.int64); z[[a,v]]=1
            z[[i for i in (b,c,d) if i!=v]]=-1; Z.append(z)
    return np.stack(Z)


def moment_filter(P,w,k,expected_targets,expected_counts):
    n=len(P); g=np.full(n,k,dtype=np.int64)
    assert int(w@g)%n==0
    q=int(w@g)//n; E=int(w@P@w)-n*q*q
    assert E==4
    y=P@w-q*g
    Z=energy_four(n); total=len(Z)
    # Object arrays keep Python integers for all exact moment computations.
    P=P.astype(object); y=y.astype(object); Z=Z.astype(object)
    R=P.copy(); v=y.copy(); targets=[]; counts=[]
    for _ in expected_counts:
        target=int(y@v)
        Z=Z[np.sum((Z@R)*Z,axis=1)==target]
        targets.append(target); counts.append(len(Z))
        R=R@P; v=P@v
    assert targets==expected_targets and counts==expected_counts
    return dict(energy=E,mean=q,initial_sign_pairs=total,moments=targets,
                remaining_sign_pairs=counts,remaining_vectors=[[int(x) for x in z] for z in Z],
                y=[int(x) for x in y])


def rectangular_trade():
    k,b=4,7;n=k*b
    B=np.array([[int((y+t-x*s)%b==0) for s in range(k) for t in range(b)]
                for x in range(k) for y in range(b)],dtype=np.int64)
    moves=[(24,16,27,5),(26,4,15,24),(17,22,4,9),(14,11,9,19)]
    for i,j,a,d in moves:
        assert B[i,a] and B[j,d] and not B[i,d] and not B[j,a]
        B[i,a]=B[j,d]=0;B[i,d]=B[j,a]=1;gram(B)
    P,g,L=gram(B);assert np.all(g==k) and np.all(B.sum(axis=1)==k)
    assert det(B)==11760 and det(P)==11760**2
    W=np.zeros((k,n),dtype=np.int64)
    for i in range(k):W[i,i*b:(i+1)*b]=1
    Z=B@W.T-1
    assert np.all(np.sum(Z*Z,axis=0)==4)
    result=moment_filter(P,W[0],k,[16,106,808,6534],[15037,104,2,0])
    return dict(N=n,k=k,det_B=11760,switches=moves,leave_degree=int(L[0].sum()),
                all_fiber_energies=[4]*4,certificate=result)


REGULAR_ROWS=[
'010000001000001000','100000000101000000','000000001001000100',
'000000100100000010','000001100010000000','000010000100000100',
'000110000000100000','000000010000010010','101000000000010000',
'010101000000000000','000010000000011000','011000000001000000',
'000000100000000101','000000011010000000','100000000010000001',
'001001000000100000','000100010000000001','000000000000101010']
IRREGULAR_ROWS=[
'00010001100000000000','00001000100000100000','00000000001000010100',
'10000000010000000001','01000010000000000001','00000000000001000110',
'00001000000000010010','10000000001000001000','11000000000010000000',
'00010000000100100000','00100001000010000000','00000000010011001000',
'00000000101110000000','00000100000100010000','01000000010000000100',
'00100010000001000000','00000001000100000010','00100100000000100000',
'00000110000000001000','00011000000000000001']


def regular_trace():
    B=matrix(REGULAR_ROWS);P,g,L=gram(B,True);n=len(B);k=3
    assert np.all(g==k) and np.trace(B)==2 and det(B)==9 and det(P)==81
    w=np.zeros(n,dtype=np.int64);w[4]=1;w[14]=-1
    z=B@w
    r=moment_filter(P,w,k,[14,56,240,1078],[1222,17,3,1])
    survivor=np.array(r['remaining_vectors'][0]);assert np.array_equal(survivor,z) or np.array_equal(survivor,-z)
    S=integral(B);T=integral(P);x=sp.Matrix(w.tolist());one=sp.ones(n,1)
    K=sp.Matrix.hstack(one,*[T**j*x for j in range(n-1)])
    kd=int(K.det(method='bareiss'));assert kd==160413108566704128
    # Both possible roots after a full Krylov reconstruction have nonzero trace.
    Rminus=sp.Rational(2*k,n)*(one*one.T)-S
    assert Rminus*Rminus==T and Rminus*one==k*one and Rminus*x==-S*x
    assert sp.trace(S)==2 and sp.trace(Rminus)==4
    # Independent trace-zero rational root with the correct row sum and an
    # integer characteristic polynomial, obtained by flipping an eigenvalue +1.
    v=sp.Matrix([1,0,0,0,-1,1,-1,0,1,1,-1,-2,0,0,0,1,0,0])
    assert S*v==v and v.dot(v)==12 and v.dot(one)==0 and v.dot(x)==-1
    R0=S-2*v*v.T/v.dot(v)
    assert R0==R0.T and R0*R0==T and R0*one==k*one and sp.trace(R0)==0
    cp=R0.charpoly().all_coeffs();assert all(t.q==1 for t in cp)
    assert any(t.q!=1 for t in R0*x)
    # A genuine graph control: replace the two loops by the original edge.
    A=B.copy();A[7,7]=A[11,11]=0;A[7,11]=A[11,7]=1
    gram(A,True);assert np.all(A.sum(axis=1)==k) and np.trace(A)==0
    return dict(N=n,k=k,leave_degree=int(L[0].sum()),det_B=9,det_P=81,
                factor_rows=REGULAR_ROWS,weight=[int(i) for i in w],certificate=r,
                krylov_det=kd,possible_traces=[2,4],trace_zero_eigenvector=list(map(int,v)),
                trace_zero_charpoly_coefficients=list(map(int,cp)),
                trace_zero_image=[str(t) for t in R0*x])


def irregular_reconstruction():
    B=matrix(IRREGULAR_ROWS);P,g,L=gram(B,True);n=len(B)
    assert sorted(g.tolist())==[3]*18+[4]*2 and np.trace(B)==2 and det(B)==166
    S=integral(B);T=integral(P);one=sp.ones(n,1);degree=sp.Matrix(g.tolist())
    # The input and output walk columns are specified from P and g alone.
    cols=[];outs=[]
    for j in range(n//2):
        cols.extend([T**j*one,T**j*degree]);outs.extend([T**j*degree,T**(j+1)*one])
    K=sp.Matrix.hstack(*cols);Y=sp.Matrix.hstack(*outs)
    kd=int(K.det(method='bareiss'));assert kd==242830064051
    R=Y*K.inv();assert R==S and sp.trace(R)==2 and R*R==T
    # Same histogram and order have a genuine hollow control.
    A=B.copy();A[12,12]=A[19,19]=0;A[12,19]=A[19,12]=1
    gram(A,True);assert np.array_equal(A.sum(axis=1),g) and np.trace(A)==0
    # Independent unconstrained trace-zero root (NOT with the prescribed degree image).
    v=sp.Matrix([-5,0,1,-2,2,-2,0,1,-4,1,3,1,1,-4,2,-3,3,1,1,2])
    assert S*v==v and v.dot(v)==111 and sum(v)==-1
    R0=S-2*v*v.T/v.dot(v);assert R0*R0==T and sp.trace(R0)==0 and R0*one!=degree
    return dict(N=n,degrees=g.tolist(),factor_rows=IRREGULAR_ROWS,det_B=166,
                krylov_det=kd,reconstructed_trace=2,loop_indices=[12,19],
                independent_trace_zero_root_has_wrong_degree_image=True)


def actual_controls():
    counts=Counter();rng=np.random.default_rng(55221)
    graphs=[]
    for G in nx.graph_atlas_g():
        if len(G)==0:continue
        A=nx.to_numpy_array(G,dtype=np.int64);P=A@A
        if np.max(P-np.diag(np.diag(P)))<=1:graphs.append(A)
    for n in range(3,19):
        if n!=4:graphs.append(nx.to_numpy_array(nx.cycle_graph(n),dtype=np.int64))
    A=matrix(REGULAR_ROWS);A[7,7]=A[11,11]=0;A[7,11]=A[11,7]=1;graphs.append(A)
    A=matrix(IRREGULAR_ROWS);A[12,12]=A[19,19]=0;A[12,19]=A[19,12]=1;graphs.append(A)
    for A in graphs:
        n=len(A);P,g,L=gram(A,True);assert np.trace(A)==0
        counts['actual_graphs']+=1;counts['irregular_graphs']+=len(set(g))>1
        S=integral(A);T=integral(P);one=sp.ones(n,1);degree=sp.Matrix(g.tolist())
        # Degree-only rational Krylov reconstruction, including singular cases.
        cols=[];outs=[];u=one;v=degree
        for _ in range(n):
            cols.extend([u,v]);outs.extend([v,T*u]);u=T*u;v=T*v
        K0=sp.Matrix.hstack(*cols);Y0=sp.Matrix.hstack(*outs)
        _,piv=K0.rref();K=K0[:,list(piv)];Y=Y0[:,list(piv)]
        Ginv=(K.T*K).inv();Pi=K*Ginv*K.T;D=Y*Ginv*K.T
        assert Pi*Pi==Pi and Pi==Pi.T and D==D.T and D*D==T*Pi
        assert D*Pi==D and D*K0==Y0 and D==S*Pi
        Q=sp.eye(n)-Pi;Pfree=T*Q
        for i in range(n):assert D[i,i]**2<=Q[i,i]*Pfree[i,i]
        counts['degree_krylov_checks']+=1;counts['diagonal_bounds']+=n
        if len(piv)==n:
            assert D==S
            counts['full_degree_krylov_controls']+=1
        # Deterministic bounded-energy regression on actual integer incidence weights.
        if n<=7:W=np.array(list(product((-1,0,1),repeat=n)),dtype=np.int64)
        else:W=rng.integers(-1,2,size=(300,n),dtype=np.int64)
        sums=W@g;W=W[sums%n==0];q=sums[sums%n==0]//n
        Z=W@A-q[:,None];Ys=Z@A;E=np.sum(Z*Z,axis=1)
        assert np.all(Z.sum(axis=1)==0) and np.all(E%2==0)
        assert np.all(Z*Z+np.abs(Z)<=E[:,None]);counts['coordinate_budget_vectors']+=len(Z)
        for z,y,e in zip(Z,Ys,E):
            if e not in (2,4,6):continue
            counts['energy_'+str(e)+'_vectors']+=1
            if e==4:assert np.count_nonzero(z==1)==np.count_nonzero(z==-1)==2 and np.count_nonzero(z)==4
            if e==6:
                if np.max(np.abs(z))==2:
                    counts['heavy_energy_six_vectors']+=1
                    assert sorted(z[z!=0].tolist()) in ([-2,1,1],[-1,-1,2])
                else:assert np.count_nonzero(z==1)==np.count_nonzero(z==-1)==3 and np.count_nonzero(z)==6
            # Collision ledger from actual support rows.  A pair of endpoints can
            # belong to at most one collision clique, and P records which pairs.
            supp=np.flatnonzero(z);cliques=[];private=Counter()
            for row in A[:,supp]:
                C=tuple(int(i) for i in np.flatnonzero(row))
                if len(C)>1:cliques.append(C)
                elif len(C)==1:private[C[0]]+=1
            pairs=Counter(p for C in cliques for p in combinations(C,2))
            assert all(pairs[a,b]==P[supp[a],supp[b]] for a,b in combinations(range(len(supp)),2))
            hist=Counter()
            for a,v in enumerate(supp):
                assert private[a]+sum(a in C for C in cliques)==g[v]
                hist[int(z[v])]+=private[a]
            for C in cliques:hist[int(sum(z[supp[a]] for a in C))]+=1
            assert all(hist[a]==np.count_nonzero(y==a) for a in set(hist)|set(y) if a!=0)
            counts['collision_ledgers']+=1
    return dict(sorted(counts.items()))


if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(trade=rectangular_trade(),regular_trace=regular_trace(),
                          irregular_reconstruction=irregular_reconstruction(),controls=actual_controls(),
                          passed=True),sort_keys=True,indent=2))
