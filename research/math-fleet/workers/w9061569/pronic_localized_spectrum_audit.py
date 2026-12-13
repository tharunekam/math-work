"""Exact integer/rational controls for localized-spectrum and finite quotients."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm
import json
import networkx as nx
import numpy as np

counts = dict(graphs=0, irregular=0, graph_compressions=0, graph_power_checks=0,
              adjacency_equitable=0, regular_centered_square_checks=0,
              leave_equitable=0, scalar_profiles=0, strict_cubic_rejections=0,
              strict_fifth_rejections=0, lattice_separations=0,
              finite_mass_checks=0, synthetic_localized_checks=0)

def partitions(n):
    yield [list(range(n))]
    yield [[i] for i in range(n)]
    masks = {1, (1 << (n-1))-1, sum(1 << j for j in range(0,n-1,2)),
             (1 << (n//2))-1}
    for b in sorted(masks):
        if 0 < b < (1 << (n-1)):
            yield [[i for i in range(n) if b >> i & 1],
                   [i for i in range(n) if not b >> i & 1]]

def eq(X,Y):
    return np.array_equal(X,Y)

for G in nx.graph_atlas_g():
    n = len(G)
    if not n: continue
    deg = [v for _,v in G.degree()]
    d = min(deg)
    if max(deg)-d>1: continue
    A = nx.to_numpy_array(G,dtype=np.int64)
    A2 = A@A
    if np.any(np.tril(A2,-1)>1): continue
    Q = np.ones((n,n),dtype=np.int64)+d*np.eye(n,dtype=np.int64)-A2
    assert np.all((Q==0)|(Q==1))
    counts['graphs']+=1
    counts['irregular']+=int(min(deg)!=max(deg))
    for cells in partitions(n):
        U=np.array([[int(i in c) for c in cells] for i in range(n)],dtype=np.int64)
        sizes=[len(c) for c in cells]
        D=lcm(*sizes)
        W=np.diag([D//s for s in sizes])
        # B,C are D times the ordinary row-average quotients.
        B=W@U.T@Q@U
        C=W@U.T@A@U
        assert np.all(B>=0)
        counts['graph_compressions']+=1
        for p in (1,3,5):
            assert np.trace(np.linalg.matrix_power(B,p))>=0
            counts['graph_power_checks']+=1
        if eq(D*Q@U,U@B):
            counts['leave_equitable']+=1
            assert eq(D*D*Q@Q@U,U@B@B)
        if eq(D*A@U,U@C):
            counts['adjacency_equitable']+=1
            J=W@U.T@np.ones((n,n),dtype=np.int64)@U
            I=np.eye(len(cells),dtype=np.int64)
            assert eq(D*B,D*J+d*D*D*I-C@C)
            if d and min(deg)==max(deg):
                # Clear the denominators D^2 n^2 d in the centered square law.
                V=n*C-d*J
                assert eq(V@V,d*D*D*n*n*I-D*n*n*B+(n-d*d)*D*n*J)
                counts['regular_centered_square_checks']+=1

for xs in combinations_with_replacement(range(-10,11),5):
    counts['scalar_profiles']+=1
    if sum(xs)>=0 and max(xs)>=-min(xs):
        cubic=sum(x**3 for x in xs)
        fifth=sum(x**5 for x in xs)
        counts['strict_cubic_rejections']+=int(cubic<0)
        counts['strict_fifth_rejections']+=int(cubic>=0 and fifth<0)
assert sum(F(x,10)**3 for x in (10,5,5,-9,-9))==F(-26,125)

for u in range(1,33):
    for v in range(1,33):
        if (u-v)%2: continue
        for w in range(-10,33):
            delta=u+v-2*w
            if delta>0:
                assert delta>=2 and delta%2==0
                counts['lattice_separations']+=1

for R in (3,7,11,15,19,23,27,31):
    L=F(R,4)
    for r in range(R,R+6):
        for t in range(101):
            p=F(t,100)
            if (1-p)*L+p*(L+8)<=F(r,4):
                assert p<=F(r-R,32)
                counts['finite_mass_checks']+=1
            if p*(L+F(1,4))<=F(1,4):
                assert p<=F(1,R+1)
                counts['finite_mass_checks']+=1

# Abstract next-rank quotient. W=224*Pi*K and W0=224*Pi*(K-J/4).
K=7*np.eye(29,dtype=np.int64)
for i in range(21,29,2):
    K[i,i+1]=K[i+1,i]=1
pi=np.array([8]*21+[7]*8,dtype=np.int64)
assert sum(pi)==224 and np.all(K@pi==56)
W=np.diag(pi)@K
I=np.eye(29,dtype=np.int64)
assert eq((W-56*I)@(W-42*I),np.zeros((29,29),dtype=np.int64))
assert np.trace(W)==25*56+4*42
# Use 4*W0, whose eigenvalues are 224,168,0.
W0=4*W-np.outer(pi,np.ones(29,dtype=np.int64))
assert eq(W0@(W0-224*I)@(W0-168*I),np.zeros((29,29),dtype=np.int64))
assert np.trace(W0)==24*224+4*168
assert np.trace(W0@W0)==24*224**2+4*168**2
assert np.all(np.diag(4*K-np.ones((29,29),dtype=np.int64))==27)
# Nonnegative localized spectral controls: two-point blocks with eigenvalues 1,-b.
for n in (64,256,1024):
    for b in (F(1,4),F(1,2),F(3,4),F(1)):
        for p in (1,3,5,7,9):
            assert 1+(-b)**p>=0
            counts['synthetic_localized_checks']+=1
        assert F(2,n)<1 and 0<=b<=1
counts['abstract_next_rank_classes']=29
counts['abstract_next_rank_visible']=28
counts['abstract_covariance']='1/4 multiplicity 24; 3/16 multiplicity 4'
print(json.dumps(counts,sort_keys=True,indent=2))
