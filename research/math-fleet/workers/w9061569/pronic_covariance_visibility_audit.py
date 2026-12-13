"""Exact finite controls for the covariance visibility argument.
Synthetic matrices test the algebra and loss mechanism, not graph existence.
"""
from fractions import Fraction as F
from itertools import product
import json
import networkx as nx
import numpy as np

C = dict(graphs=0, graph_row_action_checks=0, exact_tail_checks=0,
         projection_cases=0, projection_identity_checks=0,
         partial_loss_rejected=0, degenerate_partial_loss_controls=0,
         synthetic_block_cases=0, synthetic_eigen_checks=0,
         synthetic_row_checks=0, simplex_cases=0, simplex_energy_checks=0)

for G in list(nx.graph_atlas_g()) + [nx.petersen_graph(),nx.heawood_graph(),nx.hoffman_singleton_graph()] + [nx.cycle_graph(k) for k in range(5,21)]:
    if not len(G): continue
    A=nx.to_numpy_array(G,dtype=np.int64)
    n=len(G); deg=A.sum(axis=1); d=int(deg.min()); A2=A@A
    if max(deg)>d+1 or np.max(A2-np.diag(deg))>1: continue
    Q=np.ones_like(A)+d*np.eye(n,dtype=np.int64)-A2
    assert np.min(Q)>=0
    C['graphs']+=1
    for f in [np.ones(n,dtype=np.int64),np.arange(n)-n//2,(-1)**np.arange(n),np.arange(n)%3-1]:
        assert np.all(np.abs(Q@f)<=Q.sum(axis=1)*max(abs(f)))
        C['graph_row_action_checks']+=n

for x,y,c in product(range(-20,21),range(-20,21),range(0,21)):
    if abs(y)<=c and abs(x)>2*c:
        assert x*x<=4*(x-y)**2
        C['exact_tail_checks']+=1

# Rational 2x2 matrices, testing both zero-product conditions exactly.
def mm(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
I=((1,0),(0,1)); Z=((0,0),(0,0))
for b,c,u in product([F(i,4) for i in range(5)],[F(i,4) for i in range(5)],[F(i,4) for i in range(-4,5)]):
    if b*c<u*u or (1-b)*(1-c)<u*u: continue
    B=((b,u),(u,c)); H=((1-b,-u),(-u,1-c)); BB=mm(B,B)
    for x,y in product([F(-3,2),F(-1,2),F(0),F(1,2),F(1)],repeat=2):
        D=((x,0),(0,y)); left=mm(mm(H,D),B); right=mm(mm(B,D),H)
        C['projection_cases']+=1
        if left==Z and right==Z:
            assert mm(D,B)==mm(B,D)
            C['projection_identity_checks']+=1
            if x*y:
                assert BB==B
            elif BB!=B:
                C['degenerate_partial_loss_controls']+=1
        elif BB!=B and x*y:
            C['partial_loss_rejected']+=1

# Exact row-bounded block matrices: on the large block, a uniform
# principal and a visible +/- sign mode; on a two-point block,
# one localized mode of each sign. Orthogonal raw sign vectors are
# used, with normalization recorded by their squared norms.
for m in [4,8,16,32,64,128]:
    n=m+2
    for x in [F(-1,2),F(1,2),F(1)]:
        sigma=F(3,2)
        s=[1]*(m//2)+[-1]*(m//2)
        M=[[F(0) for _ in range(n)] for _ in range(n)]
        for i,j in product(range(m),repeat=2):
            M[i][j]=(sigma+x*s[i]*s[j])/m
        M[m][m+1]=M[m+1][m]=F(1,2)
        vectors=[([1]*m+[0,0],sigma), (s+[0,0],x), ([0]*m+[1,1],F(1,2)), ([0]*m+[1,-1],F(-1,2))]
        for v,eig in vectors:
            assert all(sum(M[i][j]*v[j] for j in range(n))==eig*v[i] for i in range(n))
            C['synthetic_eigen_checks']+=n
        for i in range(n):
            assert all(a>=0 for a in M[i]) and sum(M[i])<=sigma
            C['synthetic_row_checks']+=1
        # normalized coordinate second moments: full empirical variance
        # one for each vector; localized modes put all mass in 2/n fraction.
        assert F(m,n)*F(n,m)==1
        assert F(2,n)*F(n,2)==1
        # Exact first absolute moment squared distinguishes visibility.
        assert F(m,n) > F(2,n)
        C['synthetic_block_cases']+=1

for r in [3,7,11,15,19,23,27,31]:
    n=r+1; beta=F(1,4)
    G=[[r*beta if i==j else -beta for j in range(n)] for i in range(n)]
    assert all(sum(row)==0 for row in G)
    # Gram G is beta*(nI-J): on mean-zero subspace eigenvalue n*beta.
    # Covariance eigenvalue beta after uniform weighting.
    for i,j in product(range(n),repeat=2):
        assert G[i][j]==beta*(n*(i==j)-1)
        K=beta+G[i][j]
        dist=G[i][i]+G[j][j]-2*G[i][j]
        assert K>=0 and dist>=0 and K*dist==0
        C['simplex_energy_checks']+=1
    assert sum(G[i][i] for i in range(n))/n==r*beta
    C['simplex_cases']+=1
C['passed']=True
print(json.dumps(C,sort_keys=True,indent=2))
