"""Exact controls for quantized AQ rectangles and covariance cap.
Graph controls are genuine C4-free graphs, not large four-root witnesses.
Abstract simplex controls certify sharpness of the covariance inequality alone.
"""
from fractions import Fraction as F
from itertools import product
import json
import networkx as nx
import numpy as np

C = dict(graphs=0, regular=0, irregular=0, nearest_band=0, entries=0,
         strict_floor_entries=0, positive_AQ_entries=0, regular_row_checks=0,
         rectangle_checks=0, strict_rectangle_caps=0, exact_half_mean_rectangles=0,
         scalar_caps=0, polynomial_divisions=0, residue_checks=0,
         simplex_controls=0, simplex_kernel_checks=0, simplex_eigen_checks=0,
         finite_kernel_quadratic_checks=0, rank_three_grid_checks=0)

def check_graph(G):
    n = len(G)
    if not n:
        return
    A = nx.to_numpy_array(G, dtype=np.int64)
    A2 = A@A
    deg = A.sum(axis=1)
    d = int(deg.min())
    if max(deg)>d+1 or np.max(A2-np.diag(deg))>1:
        return
    Q = np.ones_like(A)+d*np.eye(n,dtype=np.int64)-A2
    assert np.all((Q==0)|(Q==1))
    B = Q@Q
    D = A@Q
    assert np.min(B)>=0 and np.min(D)>=0
    C['graphs'] += 1
    C['regular'] += int(max(deg)==d)
    C['irregular'] += int(max(deg)>d)
    C['nearest_band'] += int(n in (d*d+d//2,d*d+d//2+1))
    if max(deg)==d:
        s=n+d-d*d
        assert np.all(Q.sum(axis=1)==s)
        assert np.all(D.sum(axis=1)==d*s)
        C['regular_row_checks']+=n
    for a in (2,3,4,5):
        k=2*(a-1)
        S=B+k*D
        assert np.all(D<=S//k)
        for i,j in product(range(n),repeat=2):
            if i==j:continue
            C['entries']+=1
            C['positive_AQ_entries']+=int(D[i,j]>0)
            if S[i,j]<2*k:
                assert D[i,j]<=1
                C['strict_floor_entries']+=1
        # Rectangles partitioned by actual integer S-values. This is an exact
        # finite summation identity; no small graph mixing assumption is made.
        subsets=[list(range(n)),list(range(0,n,2)),list(range(1,n,2))]
        subsets += [[i] for i in range(n)]
        for I,J in product(subsets,repeat=2):
            if not I or not J:continue
            vals=S[np.ix_(I,J)]
            dd=D[np.ix_(I,J)]
            m=len(I)*len(J)
            assert int(dd.sum())<=int((vals//k).sum())
            low=vals<2*k
            assert int(dd[low].sum())<=int(low.sum())
            C['rectangle_checks']+=1
            if np.all(low):
                assert int(dd.sum())<=m
                C['strict_rectangle_caps']+=1
            if 2*int(dd.sum())==3*m:
                assert np.any(~low)
                C['exact_half_mean_rectangles']+=1

for G in nx.graph_atlas_g():
    check_graph(G)
for G in [nx.from_graph6_bytes(b'Iu?gqWcCg'),nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph(),nx.hoffman_singleton_graph()]+[nx.cycle_graph(k) for k in range(5,21)]:
    check_graph(G)

# Scalar integer cap, and positive examples achieving the exact 3/2 mean
# with constant S=2k (not a graph realization).
for k in range(1,21):
    for b,c in product(range(41),repeat=2):
        s=b+k*c
        if s<2*k: assert c<=1
        C['scalar_caps']+=1
    B=[k,0]; D=[1,2]
    assert all(b+k*c==2*k for b,c in zip(B,D)) and F(sum(D),2)==F(3,2)

# Exact polynomial division for all fixed-offset regular families.
# N=d^2+b*d+c0; the quotient constant has fractional part 1/4.
for j,a,eta,h in product(range(11),range(2,12),range(2),range(1,21)):
    d=h*(h+1); b=F(4*j+1,2); c0=j*j+j//2+eta
    N=d*d+b*d+c0
    assert N== (d+j)**2+(d+j)//2+eta
    H=a*a+2*a*b-a+b*b-c0
    P=d**4-2*a*d**3+a*(a-1)*d*d
    quo=d*d-(2*a+b)*d+H
    rem=d*(-a*a*b-2*a*b*b+a*b+2*a*c0-b**3+2*b*c0)-a*a*c0-2*a*b*c0+a*c0-b*b*c0+c0*c0
    assert P==N*quo+rem
    assert H%1==F(1,4)
    sigma=b+1; k=2*(a-1); C0=sigma*sigma+k*sigma
    beta=C0-k*(sigma+F(1,2))
    assert beta==sigma*sigma-(a-1)
    C['polynomial_divisions']+=1
    # Least strictly positive representative in the exact diagonal lattice.
    L=(b*d-H)%(2*k)
    assert 0<L<2*k and L%1==F(3,4)
    C['residue_checks']+=1

# Abstract centered simplex Gram laws: K=beta*J+G is nonnegative,
# with row mean beta and covariance beta on a rank-r space.
for a,residue,beta,r in [(2,0,F(5,4),3)]+[(3,i,F(1,4),4*((i-2)%8)+3) for i in range(8)]:
    n=r+1; L=beta*r
    H=[[L if i==j else -beta for j in range(n)] for i in range(n)]
    K=[[x+beta for x in row] for row in H]
    assert all(sum(row)==0 for row in H)
    # H = beta*(nI-J) exactly, so the constant vector is its sole
    # zero eigenvector, with n*beta on the full mean-zero space.
    assert all(H[i][j]==beta*(n*int(i==j)-1) for i,j in product(range(n),repeat=2))
    assert all(K[i][j]==n*beta*int(i==j) for i,j in product(range(n),repeat=2))
    assert all(x>=0 for row in K for x in row)
    C['simplex_controls']+=1
    C['simplex_kernel_checks']+=n*n
    C['simplex_eigen_checks']+=r
    # Finite kernel budget with several signed test functions.
    for f in ([1]*n,list(range(n)),[(-1)**i*(i+1) for i in range(n)]):
        lhs=sum(K[i][j]*f[i]*f[j] for i,j in product(range(n),repeat=2))/n**2
        rhs=beta*sum(F(x*x) for x in f)/n
        assert lhs<=rhs
        C['finite_kernel_quadratic_checks']+=1

# Additional genuinely non-diagonal nonnegative symmetric kernels,
# uniform stationary law and rational test functions.
for n in range(2,11):
    for shift in range(n):
        K=[[F(int((i-j)%n==shift)+int((j-i)%n==shift),2) for j in range(n)] for i in range(n)]
        assert all(sum(row)==1 for row in K)
        for f in (list(range(n)),[(-1)**i*(i+1) for i in range(n)]):
            assert sum(K[i][j]*f[i]*f[j] for i,j in product(range(n),repeat=2))<=sum(x*x for x in f)
            C['finite_kernel_quadratic_checks']+=1

# Rank-three signed scalar covariance budget. Exact grid only supplements
# the continuous proof; the proof uses the same inequalities, not the grid.
for xyz in product(range(-30,21),repeat=3):
    if sum(xyz)<-30:continue
    vals=[F(t,20) for t in xyz]
    assert sum(min(F(5,4),x*x) for x in vals)<F(15,4)
    C['rank_three_grid_checks']+=1

print(json.dumps(dict(C,shift_three_bounds=[27,31,3,7,11,15,19,23],passed=True),sort_keys=True,indent=2))
