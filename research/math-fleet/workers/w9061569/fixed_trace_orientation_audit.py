"""Exact checks for fixed odd-trace quadratic orientations.
All asymptotic budgets are scalar necessary conditions, not graph constructions.
"""
from fractions import Fraction as F
import json
import networkx as nx
import numpy as np

cnt=dict(graphs=0,irregular=0,near_band=0,triangle_row_checks=0,high_band_checks=0,
         trace_identities=0,polynomial_matrix_checks=0,diagonal_checks=0,
         high_diagonal_checks=0,scalar_quartics=0,gap_checks=0,positive_gaps=0,
         mirror_profiles=0,negative_mass_profiles=0,linear_budget_profiles=0)

def check(G):
    n=len(G)
    if not n:return
    A=nx.to_numpy_array(G,dtype=np.int64);I=np.eye(n,dtype=np.int64);J=np.ones_like(A)
    deg=A.sum(1);d=int(deg.min());u=deg-d;num=int(u.sum())
    if u.max()>1:return
    A2=A@A
    if (A2-np.diag(deg)).max()>1:return
    q=np.diag(A2@A);H=A@u;s0=n+d-d*d;M=d*I-A2;Q=J+M
    assert np.all((Q==0)|(Q==1))
    assert np.array_equal(np.sum(Q-A,1),n-d*d-d*u-H-u)
    assert np.array_equal(np.sum((Q-A)==-1,1),q)
    assert np.all(q>=d*d+d*u+H+u-n)
    cnt['triangle_row_checks']+=n
    band=n in (d*d+d//2,d*d+d//2+1)
    if band:
        assert np.all(2*q[u==1]>=d)
        cnt['high_band_checks']+=num
    assert int(np.trace(Q@Q))==n*s0-(2*d+1)*num
    assert int(np.trace(A@Q))==n*d+num-int(q.sum())
    cnt['trace_identities']+=2
    cnt['graphs']+=1;cnt['irregular']+=int(num>0);cnt['near_band']+=int(band)
    for T in (1,3,5,7):
        for B,C in ((0,0),(-2,3),(3,-2),(1,1),(0,6)):
            k=T-1;ell=T-B-C;m=C-T*B;gamma=-T*d+B*C
            P=(A2+A+(B-d)*I)@(A2-T*A+(C-d)*I)
            assert np.array_equal(P,M@M+k*A@M+ell*M+m*A+gamma*I)
            # Avoid fractions in the symmetrization (k even).
            K=Q@Q+(k//2)*(A@Q+Q@A)+ell*Q+m*A+gamma*I
            assert np.array_equal(K-P,M@J+J@M+J@J+(k//2)*(A@J+J@A)+ell*J)
            cnt['polynomial_matrix_checks']+=1
            assert np.array_equal(np.diag(K),s0-d*u-H+k*(d+u-q)+ell*(1-u)+gamma)
            cnt['diagonal_checks']+=n
            if band:
                assert np.all(2*np.diag(K)[u==1]<=-d+2*(1+k+B*C))
                cnt['high_diagonal_checks']+=num

for G in nx.graph_atlas_g():check(G)
check(nx.from_graph6_bytes(b'Iu?gqWcCg'))
for n in range(5,40):check(nx.cycle_graph(n))
for G in (nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph()):check(G)
for T in range(3,100,2):
    for i in range(501):
        p=F(i,500)
        if 1+(T*T-1)*p<=F(3,2):
            assert 1-(T+1)*p>=1-F(1,2*(T-1))
            cnt['mirror_profiles']+=1
        if -(T-1)*p>=0:
            assert p==0
            cnt['negative_mass_profiles']+=1
    for B in range(-4,5):
        for C in range(-4,5):
            k=T-1;ell=T-B-C;m=C-T*B
            gap=(2+ell)*(1-F(1,2*k))+k+m-(F(9,4)+F(3*k,2))
            assert gap==F(T,2)+F(1,4)-(T+1)*B-F(2+T-B-C,2*k)
            cnt['gap_checks']+=1;cnt['positive_gaps']+=int(gap>0)
            for d in (6,101,10000):
                for xi in (-17,-2,0,5,19):
                    x=F(xi,3);g=d-x*x;gamma=-T*d+B*C
                    assert (x*x+x+B-d)*(x*x-T*x+C-d)==g*g+k*x*g+ell*g+m*x+gamma
                    cnt['scalar_quartics']+=1
for i in range(101):
    a=F(i,400);E=F(1,2)-2*a
    for j in range(101):
        R=F(j,1000)
        if a<=F(9,2)*R and E<=F(9,4)*R:
            assert R>=F(2,45)
            cnt['linear_budget_profiles']+=1
print(json.dumps(cnt,indent=2,sort_keys=True))
