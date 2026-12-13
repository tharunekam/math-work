"""Exact integer/rational checks for the edge-retained quartic obstruction.
Graph controls test finite lemmas, not realizability of asymptotic spectra.
"""
import json
from fractions import Fraction as F
import networkx as nx
import numpy as np

count=dict(graphs=0, irregular=0, near_band=0, edge_entries=0,
           edge_square_entries=0, exact_rank_transfer=0, signed_diagonals=0,
           high_degree_diagonals=0, trace_bounds=0, strict_trace_bounds=0,
           positive_trace_bounds=0, regular_spectral_polynomial=0,
           scalar_polynomials=0, positive_gap_identities=0)

def check(G):
    n=len(G)
    if not n:return
    A=nx.to_numpy_array(G,dtype=np.int64);I=np.eye(n,dtype=np.int64);J=np.ones_like(A)
    deg=A.sum(1);d=int(deg.min());u=deg-d;m=int(u.sum())
    if u.max()>1:return
    A2=A@A
    if (A2-np.diag(deg)).max()>1:return
    A3=A2@A;q=np.diag(A3);H=A@u;s=n+d-d*d
    Q=J+d*I-A2;Q2=Q@Q;W=A@Q;F0=Q-A;Fstar=d*I-A2-A
    assert np.all((Q==0)|(Q==1))
    count['graphs']+=1;count['irregular']+=int(m>0)
    count['near_band']+=int(n in (d*d+d//2,d*d+d//2+1))
    for i,j in zip(*np.nonzero(A)):
        assert W[i,j]==Q[j,j]
        assert Q2[i,j]>=(2-u[i]-u[j])*Q[i,j]
        count['edge_entries']+=1
    for i in range(n):
        for j in range(n):
            if i!=j:
                assert Q2[i,j]>=(Q[i,i]+Q[j,j])*Q[i,j]
                count['edge_square_entries']+=1
    trAQ=int(np.trace(W));trAQ2=int(np.trace(A@Q2))
    assert trAQ==n*d+m-int(q.sum())
    assert int(np.trace(A2@Q))==d*(n-m)
    assert trAQ2>=2*trAQ-2*(d+1)*m
    for a in (2,3,4,5,8):
        k=2*(a-1);c=a*(a-1);b=c-(2*a-1);s0=(2*a-1)*d
        P=(A2+A-d*I)@(A2-(2*a-1)*A+(c-d)*I)
        K=F0@F0-c*F0+a*(A@F0+F0@A)
        assert np.array_equal(K-P,Fstar@J+J@Fstar+J@J-c*J+a*(A@J+J@A))
        count['exact_rank_transfer']+=1
        assert np.array_equal(np.diag(K),n-d*d-d*u-H-u-k*q-c*(1-u))
        count['signed_diagonals']+=n
        # High-degree estimate uses the actual near-band order.
        if n in (d*d+d//2,d*d+d//2+1):
            assert np.all(2*np.diag(K)[u==1]<=-d)
            count['high_degree_diagonals']+=m
        S=Q2+k*W-b*Q+c*A
        tr=int(np.trace(A@S))
        lb=(2-b)*trAQ+k*d*(n-m)+c*(n*d+m)-2*(d+1)*m
        assert tr>=lb
        count['trace_bounds']+=1;count['strict_trace_bounds']+=int(tr>lb)
        count['positive_trace_bounds']+=int(lb>0)
        # Exact nonprincipal polynomial identity in the regular case,
        # clearing the denominator in the principal subtraction.
        if m==0:
            principal=s*s+k*d*s-b*s+c*d
            pd=(d*d+d-d)*(d*d-(2*a-1)*d+c-d)
            assert np.array_equal(n*(S-s0*I-P),(principal-s0-pd)*J)
            count['regular_spectral_polynomial']+=1

for G in nx.graph_atlas_g():check(G)
check(nx.from_graph6_bytes(b'Iu?gqWcCg'))
for n in range(5,40):check(nx.cycle_graph(n))
for G in (nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph()):check(G)
for ai in range(4,101):
    a=F(ai,2);k=2*(a-1);c=a*(a-1);b=c-(2*a-1)
    gap=k+c+(2-b)*(1-1/(4*(a-1)))-(3*a-F(3,4))
    assert gap==a*(5*a-8)/(4*(a-1))>0
    count['positive_gap_identities']+=1
    for d in (1,2,6,20,101,10000):
        for xi in range(-31,32):
            x=F(xi,3);g=d-x*x
            P=(x*x+x-d)*(x*x-(2*a-1)*x+c-d)
            assert g*g+k*x*g-b*g+c*x==P+(2*a-1)*d
            count['scalar_polynomials']+=1
print(json.dumps(count,indent=2,sort_keys=True))
