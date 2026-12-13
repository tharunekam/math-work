"""Exact irregular degree, walk, projected mean and rank-transfer ledgers."""
import json
import networkx as nx
import numpy as np

counts=dict(graphs=0,irregular=0,near_band=0,diagonal_rows=0,
            signed_rows=0,high_rows=0,projected_rows=0,trace_ledgers=0,
            cube_bounds=0,rank_transfers=0)

def check(G):
    n=len(G)
    if n==0:return
    A=nx.to_numpy_array(G,dtype=np.int64); I=np.eye(n,dtype=np.int64); J=np.ones_like(A)
    deg=A.sum(axis=1); d=int(deg.min()); u=deg-d
    if u.max()>1:return
    A2=A@A
    if (A2-np.diag(deg)).max()>1:return
    H=A@u; m=int(u.sum()); q=np.diag(A2@A); s=n+d-d*d
    Q=J+d*I-A2; F=Q-A
    assert (Q>=0).all() and (Q<=1).all()
    assert (Q.sum(axis=1)==s-d*u-H).all()
    assert (np.diag(A2@A2)==2*d*d-d+3*d*u+H).all()
    assert (q%2==0).all()
    v=n*u-m
    Av=A@v
    assert int(Av.sum())==m*(n-m)
    assert np.array_equal(n*Av-int(Av.sum()),n*n*H-n*m*(d+u)-m*(n-m))
    counts['projected_rows']+=n
    counts['graphs']+=1; counts['irregular']+=int(m>0)
    counts['near_band']+=int(n in (d*d+d//2,d*d+d//2+1))
    lower=(n-m)+3*int((s-H[u==0]-1).sum())
    assert np.trace(Q@Q@Q)>=lower
    counts['cube_bounds']+=1
    for a in (2,3):
        t=2*a-1; L=a*(a-1)
        P=(A2+A-d*I)@(A2-t*A+(L-d)*I)
        assert (np.diag(P)==d*d-2*a*d-2*(a-1)*q+(d+a*a-3*a+1)*u+H).all()
        counts['diagonal_rows']+=n
        K=F@F-L*F+a*(A@F+F@A)
        diag=n-d*d-d*u-H+(1-t)*q-u-L*(1-u)
        assert np.array_equal(np.diag(K),diag)
        counts['signed_rows']+=n;counts['high_rows']+=m
        # Exact column-span certificate for K-P: J²+JM+MJ-LJ+a(AJ+JA).
        M=d*I-A2-A
        assert np.array_equal(K-P,J@J+J@M+M@J-L*J+a*(A@J+J@A))
        counts['rank_transfers']+=1
    R=(7*d*d-10*d)*I-10*A2@A+(-7*d-1)*A2+(4*d+10)*A
    assert int(np.trace(R))==-11*n*d-10*int(q.sum())-(7*d+1)*m
    counts['trace_ledgers']+=1

for G in nx.graph_atlas_g():check(G)
check(nx.from_graph6_bytes(b'Iu?gqWcCg'))
for n in range(5,40):check(nx.cycle_graph(n))
check(nx.petersen_graph());check(nx.heawood_graph());check(nx.desargues_graph())
print(json.dumps(counts,indent=2,sort_keys=True))
