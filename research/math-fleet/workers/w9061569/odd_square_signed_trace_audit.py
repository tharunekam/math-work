#!/usr/bin/env python3
"""Deterministic exact integer/rational audits of the G23 signed trace note.
Polarity matrices are block-identity controls, not saturated graph witnesses.
"""
import itertools, json, random
from fractions import Fraction
import networkx as nx
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

rng = random.Random(5522311)
counts = {}
def tick(k, n=1): counts[k] = counts.get(k, 0) + n

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for d in range(lo,n+1):
        for tail in partitions(n-d,d): yield (d,)+tail

def inertia(M):
    A = [list(map(Fraction,row)) for row in M]
    pos=neg=zero=0
    while A:
        n=len(A)
        ix=next((i for i in range(n) if A[i][i]),None)
        if ix is not None:
            P=[ix]+[i for i in range(n) if i!=ix]
            A=[[A[i][j] for j in P] for i in P]
            v=A[0][0]; pos+=v>0; neg+=v<0
            A=[[A[i][j]-A[i][0]*A[0][j]/v for j in range(1,n)] for i in range(1,n)]
            continue
        ij=next(((i,j) for i in range(n) for j in range(i+1,n) if A[i][j]),None)
        if ij is None:
            zero+=n; break
        i,j=ij; P=[i,j]+[k for k in range(n) if k not in ij]
        A=[[A[i][j] for j in P] for i in P]; v=A[0][1]
        pos+=1; neg+=1
        A=[[A[i][j]-(A[i][0]*A[1][j]+A[i][1]*A[0][j])/v for j in range(2,n)] for i in range(2,n)]
    return pos,neg,zero

def test_partition(ds, direct=False):
    k=sum(ds); g=len(ds); t=ds.count(1); z=g-t
    M=[[ds[i]*ds[j]+(ds[i]*(ds[i]-2) if i==j else 0) for j in range(g)] for i in range(g)]
    p,q,n=inertia(M); q+=k-g
    assert p+q+n==k and q>=k//2 and k<=2*q+1
    assert k-z-t+max(t-1,0)<=q
    tick('partition_inertias'); tick('sharp_negative_index',q==k//2)
    if direct:
        labels=[i for i,d in enumerate(ds) for _ in range(d)]
        full=[[1+(labels[i]==labels[j])-2*(i==j) for j in range(k)] for i in range(k)]
        assert inertia(full)==(p,q,n)
        tick('direct_full_inertias')

for k in range(2,19):
    for ds in partitions(k): test_partition(ds,k<=9)
for _ in range(200):
    ds=tuple(rng.randrange(1,12) for _ in range(rng.randrange(1,12)))
    if sum(ds)>=2: test_partition(ds)

# Centered compression bound for real graph adjacency, using only equal-degree
# induced classes and the exact leave ledger. All arithmetic is integral.
for G in nx.graph_atlas_g():
    n=len(G)
    if n<2: continue
    A=nx.to_numpy_array(G,dtype=np.int64); P=A@A
    off=P.copy(); np.fill_diagonal(off,0)
    if (off>1).any(): continue
    L=(np.ones((n,n),dtype=np.int64)-off); np.fill_diagonal(L,0)
    degrees=A.sum(axis=1)
    tick('c4_free_graphs')
    for d in set(map(int,degrees)):
        C=np.where(degrees==d)[0]
        if len(C)<2: continue
        AC=A[np.ix_(C,C)]; LC=L[np.ix_(C,C)]
        ell=int(max(LC.sum(axis=1)))
        for _ in range(8):
            u=np.array([rng.randrange(-5,6) for _ in C],dtype=np.int64)
            u[-1]=-sum(u[:-1]); nrm=int(u@u)
            if nrm==0: continue
            z=A[:,C]@u; y=AC@u
            assert int(z@z)==(d-1)*nrm-int(u@LC@u)
            assert int(y@y)<=int(z@z)<=(d-1+ell)*nrm
            tick('centered_graph_norms'); tick('nonzero_leave_norm_controls',ell>0)
            tick('sharp_norm_controls',int(y@y)==(d-1+ell)*nrm)

# Row/column sum norm for actual rectangular binary matrices.
for _ in range(1000):
    m,n=rng.randrange(2,16),rng.randrange(2,25)
    R=np.zeros((m,n),dtype=np.int64)
    for j in range(n):
        R[rng.sample(range(m),2),j]=1
    rowcap=int(max(R.sum(axis=1)))
    v=np.array([rng.randrange(-8,9) for _ in range(m)],dtype=np.int64)
    z=R.T@v
    assert int(z@z)<=2*rowcap*int(v@v)
    tick('rectangular_norms')

# Exact block-kernel positive controls. Full B is a projective polarity matrix
# or a signed row-sum-preserving perturbation confined to the V block. The
# controls exercise the block lemma but are not high-mean saturated graphs.
def polarity(d):
    pts=[(1,x,y) for x in range(d) for y in range(d)]+[(0,1,y) for y in range(d)]+[(0,0,1)]
    B=np.array([[int(sum(a*b for a,b in zip(x,y))%d==0) for y in pts] for x in pts],dtype=np.int64)
    n=len(B); assert np.array_equal(B@B,d*np.eye(n,dtype=np.int64)+np.ones((n,n),dtype=np.int64))
    return B

def mat(A): return sp.Matrix(A.tolist())
def rank(A): return DomainMatrix.from_Matrix(mat(A)).rank()
def block_test(B,d,U):
    N=len(B); V=sorted(set(range(N))-set(U)); U=sorted(U)
    assert len(U)==len(V)+1
    Delta=B@B-d*np.eye(N,dtype=np.int64)-np.ones((N,N),dtype=np.int64)
    assert np.all(B.sum(axis=1)==d+1) and np.array_equal(B,B.T)
    assert not Delta[U,:].any() and not Delta[:,U].any()
    A0=B[np.ix_(U,U)]; C0=B[np.ix_(V,V)]; F=B[np.ix_(U,V)]; E=Delta[np.ix_(V,V)]
    assert not (F@E).any() and not E.sum(axis=1).any() and np.array_equal(C0@E,E@C0)
    r=rank(E); n=len(V)-rank(F)
    assert r%2==0 and n>=r
    FM=mat(F); AM=mat(A0); CM=mat(C0); EM=mat(E)
    Ku=FM.T.col_join(sp.ones(1,len(U))).nullspace()
    Kv=FM.col_join(sp.ones(1,len(V))).nullspace()
    Kz=FM.col_join(sp.ones(1,len(V))).col_join(EM).nullspace()
    eu=n+1-len(Ku); ev=n-len(Kv)
    assert eu+ev==1 and ev==n%2 and len(Ku)==2*((n+1)//2)
    assert len(Kv)==r+len(Kz) and len(Kz)%2==0
    tick('rectangular_block_controls'); tick('nonzero_defect_controls',r>0)
    tick('even_nullity_controls',n%2==0); tick('odd_nullity_controls',n%2==1)
    tick('max_defect_rank',0); counts['max_defect_rank']=max(counts['max_defect_rank'],r)
    for u in Ku:
        y=AM*u
        assert FM.T*y==sp.zeros(len(V),1) and sum(y)==0 and AM*y==d*u
        tick('centered_old_basis_checks')
    for v in Kz:
        y=CM*v
        assert FM*y==sp.zeros(len(U),1) and sum(y)==0 and EM*y==sp.zeros(len(V),1) and CM*y==d*v
        tick('centered_new_basis_checks')
    # Verify characteristic divisibility on manageable controls; on the larger
    # controls the invariant basis checks certify it without forming a charpoly.
    if len(U)<=29:
        t=sp.Symbol('t'); cp=AM.charpoly(t).as_poly(); fac=sp.Poly((t*t-d)**((n+1)//2),t)
        assert cp.rem(fac).is_zero
        tick('characteristic_divisibility_checks')

for d in (3,5,7,11):
    B=polarity(d); N=len(B); u=(N+1)//2
    for _ in range(4): block_test(B,d,rng.sample(range(N),u))
    if d<5: continue
    for pairs in (1,1,2,2,3):
        if 2*pairs*d+2*pairs>N-u: continue
        idx=rng.sample(range(N),2*pairs)
        good=[j for j in range(N) if j not in idx and all(B[j,idx[i]]==B[j,idx[i+1]] for i in range(0,len(idx),2))]
        if len(good)<u: continue
        U=rng.sample(good,u); B1=B.copy()
        for i in range(0,len(idx),2):
            v=np.zeros(N,dtype=np.int64); v[idx[i]]=1;v[idx[i+1]]=-1
            B1+=rng.choice([-2,-1,1,2])*np.outer(v,v)
        block_test(B1,d,U)
        if pairs>=2:
            # Leave the second pair unperturbed to retain a square-D complement.
            v=np.zeros(N,dtype=np.int64); v[idx[0]]=1; v[idx[1]]=-1
            block_test(B+np.outer(v,v),d,U)

# Scalar budget checks: no floating-point roots. If x^2<=a,b budgets, the
# weighted inequalities in the proof provide the exact cross-term estimates.
for _ in range(20000):
    D=rng.randrange(5,10**12); p=rng.randrange(2,10000); q=rng.randrange(2,10000)
    r=p+q; w=min(p,q); s=rng.randrange(0,4*w*D+1)
    b2=p*((8*q+2)*s+2*(D+1)); a2=5*r*r*D
    assert b2<=37*p*q*w*D and 8*p*q*w<=r**3 and p*q*w==w*w*(r-w)
    assert 4*a2<=5*r**3*D and 8*b2<=37*r**3*D
    assert 6*a2+3*b2<=22*r**3*D
    assert 2*a2+2*b2<=D*(10*r*r+74*w*w*(r-w))
    tick('exact_scalar_budgets')
print(json.dumps({'all_checks_passed':True,'counts':dict(sorted(counts.items())), 'scope':'Exact graph, principal inertia, and partial block controls; no full saturated witness.'},indent=2))
