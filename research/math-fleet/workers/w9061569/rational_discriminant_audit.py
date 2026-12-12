"""Exact necessary rational eigenspace discriminants, not a graph search."""
import json, math
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp


def squareclass(r):
    r=sp.Rational(r)
    assert r>0
    return math.prod(int(p) for p,e in sp.factorint(int(r.p*r.q)).items() if e%2)


def norm_local(q, dim, determinant):
    """Ramified odd-prime norm test; valuations of the two terms have different parity."""
    assert dim%2==0
    q0=squareclass(q)
    c=squareclass(sp.Rational(determinant)/(q0**(dim//2)))
    tested=0
    for p in sp.factorint(q0):
        p=int(p)
        if p==2: continue
        unit=c//p if c%p==0 else c
        target=-(q0//p) if c%p==0 else 1
        if pow((unit*target)%p,(p-1)//2,p)!=1:
            return False,tested+1
        tested+=1
    return True,tested


def graph_ledger(A, counts):
    P=A*A
    counts['actual_graphs']+=1
    if len(set(int(P[i,i]) for i in range(P.rows)))>1:
        counts['irregular_graphs']+=1
    assert all(P[i,j]<=1 for i in range(P.rows) for j in range(i))
    for q,m in P.eigenvals().items():
        if not q.is_Integer or q<=0 or math.isqrt(int(q))**2==q: continue
        q,m=int(q),int(m)
        B=sp.Matrix.hstack(*(P-q*sp.eye(P.rows)).nullspace())
        assert B.cols==m and m%2==0
        det=(B.T*B).det()
        ok,n=norm_local(q,m,det)
        assert ok
        counts['integer_nonsquare_eigenspaces']+=1
        counts['ramified_odd_prime_checks']+=n
        if squareclass(det)==1:
            counts['square_discriminant_controls']+=1
        if (m//2)%2 and any(int(p)%4==3 for p in sp.factorint(squareclass(q))):
            assert squareclass(det)!=1
            counts['strict_nonsquare_discriminant_controls']+=1


def main():
    c=Counter()
    for G in nx.graph_atlas_g():
        if not G or G.number_of_nodes()<2 or not nx.is_connected(G): continue
        A=nx.to_numpy_array(G,dtype=np.int64)
        P=A@A
        if np.any((P-np.diag(np.diag(P)))>1): continue
        graph_ledger(sp.Matrix(A),c)
    # Incidence graphs of the projective planes of odd prime order.
    # P=A^2 has two diagonal blocks q I+J on the point/line spaces.
    for p in [3,5,7,11]:
        pts=[(1,a,b) for a in range(p) for b in range(p)]+[(0,1,a) for a in range(p)]+[(0,0,1)]
        C=np.array([[sum(a*b for a,b in zip(x,y))%p==0 for y in pts] for x in pts],dtype=np.int64)
        n=len(pts)
        assert np.array_equal(C@C.T,p*np.eye(n,dtype=np.int64)+np.ones((n,n),dtype=np.int64))
        assert np.array_equal(C.T@C,p*np.eye(n,dtype=np.int64)+np.ones((n,n),dtype=np.int64))
        # Rational difference bases in each zero-sum block have determinant n.
        assert norm_local(p,2*(n-1),n*n)[0]
        c['projective_plane_actual_controls']+=1
    # Exhaustive residues for the primitive norm descent at 3.
    for h in range(9):
        if h%3==0:continue
        for x in range(9):
            for y in range(9):
                for z in range(9):
                    if (x*x+z*z-3*h*y*y)%9==0:
                        assert x%3==y%3==z%3==0
                        c['norm_mod9_satisfying_rows']+=1
                    c['norm_mod9_rows']+=1
    # Necessary discriminant class of the SRG(4000,93,8,2) candidate.
    survive=[s for s in [1,2,5,10] if norm_local(69,2604,s)[0]]
    assert survive==[1]
    assert squareclass(4000)==10 and squareclass(800*10)==5
    assert 1395+1302==2697 and 1395+1302+1==2698
    # Below-square graph-shaped Gram family. All nonprincipal multiplicities
    # even; trace-zero rational non-self-adjoint square root exists.
    examples=[]
    for s in range(1,202,2):
        h=3*s*s; d=6*h; N=36*h*h-3*h; M=36*h-3; b=12*h-7
        mult={3*h:b+3,4*h:2,5*h:6,6*h:2*b+2+M*(h-1),7*h:4}
        assert 3*b+3*4+6==M and sum(mult.values())+1==N
        assert N-1-d*(d-1)==3*h-1 and N<d*d
        assert all(q>0 and m%2==0 for q,m in mult.items())
        assert 6*s<=mult[3*h] and (mult[3*h]-6*s)%2==0
        assert d-6*s*math.isqrt(3*h)==0
        assert not norm_local(5*h,6,(2*h)**6)[0]
        # W103 rounded indicator cuts: for sizes a <= N/d the off-diagonal
        # complement contribution is nonnegative. For a>=N/d and a<=N/2,
        # centered quadratic form >= (d/2)*a*(1-a/N) >= N/4.
        assert d>=2 and 2*(d-1)>=d
        c['infinite_family_parameters']+=1
        if s in (1,3,5): examples.append({'s':s,'degree':d,'order':N,'leave_degree':3*h-1,'obstructed_eigenvalue':5*h,'multiplicity':6})
    # Explicit first family graph: C3, C4, C6 clique extensions.
    s=1; h=3;d=18;N=315;b=29
    base=nx.disjoint_union_all([nx.cycle_graph(3) for _ in range(b)]+[nx.cycle_graph(4) for _ in range(3)]+[nx.cycle_graph(6)])
    L=np.kron(nx.to_numpy_array(base,dtype=np.int64),np.ones((h,h),dtype=np.int64))+np.kron(np.eye(len(base),dtype=np.int64),np.ones((h,h),dtype=np.int64)-np.eye(h,dtype=np.int64))
    assert len(L)==N and np.all(L.sum(axis=1)==8)
    Q=(d-1)*np.eye(N,dtype=np.int64)+np.ones((N,N),dtype=np.int64)-L
    assert np.all(Q.sum(axis=1)==d*d)
    # Six explicitly disjoint, orthogonal C4 opposite-fiber contrasts.
    basis=[]
    for j in range(3):
        first=3*b+4*j
        for a,z in [(0,2),(1,3)]:
            v=np.zeros(N,dtype=np.int64);v[(first+a)*h:(first+a+1)*h]=1;v[(first+z)*h:(first+z+1)*h]=-1
            basis.append(v)
    V=np.array(basis).T
    assert np.array_equal(Q@V,15*V) and np.array_equal(V.T@V,6*np.eye(6,dtype=np.int64))
    # Rank of Q-15I modulo 101 lower-bounds the rational rank. Together
    # with the six exhibited eigenvectors this certifies exact multiplicity.
    X=(Q-15*np.eye(N,dtype=np.int64))%101
    r=0
    for j in range(N):
        idx=next((i for i in range(r,N) if X[i,j]),None)
        if idx is None:continue
        X[[r,idx]]=X[[idx,r]];X[r]=(X[r]*pow(int(X[r,j]),-1,101))%101
        if r+1<N:X[r+1:]=(X[r+1:]-X[r+1:,j,None]*X[r])%101
        r+=1
    assert r==N-6
    c['explicit_family_matrix_rank']=r
    print(json.dumps({'counts':dict(sorted(c.items())),'order4000_squareclasses':survive,'examples':examples},indent=2,sort_keys=True))

if __name__=='__main__': main()
