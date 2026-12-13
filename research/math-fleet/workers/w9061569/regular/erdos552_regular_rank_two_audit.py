"""Exact regular-graph and scalar controls; no large near-band realization claim."""
import json
from fractions import Fraction as F
import networkx as nx
import numpy as np

counts = dict(graphs=0, diagonal_rows=0, cube_matrix_identities=0,
              trace_ledgers=0, quotient_identities=0, residue_checks=0,
              two_root_scalar_profiles=0, quarter_lattice_control_checks=0)

def check_graph(G):
    n=len(G)
    if not n or len(set(dict(G.degree()).values()))!=1: return
    d=next(iter(dict(G.degree()).values()))
    A=nx.to_numpy_array(G,dtype=np.int64); I=np.eye(n,dtype=np.int64)
    A2=A@A
    if np.max(A2-d*I)>1: return
    Q=np.ones_like(A)+d*I-A2
    s=n+d-d*d
    assert (Q.sum(axis=1)==s).all() and (Q>=0).all()
    assert np.trace(Q@Q@Q)>=n*(3*s-2)
    T=int(np.trace(A2@A)); counts['graphs']+=1
    for a in (2,3):
        P=(A2+A-d*I)@(A2-(2*a-1)*A+(a*(a-1)-d)*I)
        q=np.diag(A2@A)
        assert (q%2==0).all()
        assert (np.diag(P)==d*d-2*a*d-2*(a-1)*q).all()
        counts['diagonal_rows']+=n
        pd=d*d*(d*d-2*a*d+a*(a-1))
        assert (P.sum(axis=1)==pd).all()
    B=d*I-A2
    P=(A2+A-d*I)@(A2-3*A+(2-d)*I)
    R=(7*d*d-10*d)*I-10*A2@A+(-7*d-1)*A2+(4*d+10)*A
    assert np.array_equal(B@B@B,(d*I-A2-2*A-5*I)@P+R)
    counts['cube_matrix_identities']+=1
    assert int(np.trace(R))==-11*n*d-10*T
    r_d=-17*d**3+10*d*d
    assert int(np.trace(Q@Q@Q))==s**3-r_d+int(np.trace(R))+int(np.trace((d*I-A2-2*A-5*I)@P))- (d-d*d-2*d-5)*d*d*(d*d-4*d+2)
    counts['trace_ledgers']+=1

for G in nx.graph_atlas_g(): check_graph(G)
for n in range(5,35): check_graph(nx.cycle_graph(n))
check_graph(nx.petersen_graph()); check_graph(nx.heawood_graph()); check_graph(nx.desargues_graph()); check_graph(nx.dodecahedral_graph())

for h in range(1,1001):
    d=h*(h+1)
    for eta in (0,1):
        N=d*d+d//2+eta
        for a in (2,3):
            pd=d*d*(d*d-2*a*d+a*(a-1))
            H=d*d-(2*a+F(1,2))*d+a*a-eta+F(1,4)
            rem=d*(-F(a*a,2)+2*a*eta+eta-F(1,8))-a*a*eta+eta*eta-F(eta,4)
            assert F(pd,N)==H+F(rem,N)
            counts['quotient_identities']+=1
            l=4*(a-1)
            for q in (0,2,4,d-(d%2)):
                z=4*(F(d,2)+eta-a*a-F(1,4)-2*(a-1)*q)
                assert z.denominator==1
                assert (int(z)-(4*(d//2+eta-a*a)-1))%(4*l)==0
                if (d//2+eta)%8==0 and z>=0:
                    assert z >= (15 if a==2 else 27)
                if a==3 and (d//2+eta)%8==1 and z>=0: assert z>=31
                counts['residue_checks']+=1

# Exact rational limiting scalar checks, separate from graph tests.
for i in range(-150,101):
    x=F(i,100)
    for j in range(-150,101):
        y=F(j,100)
        if x*x+y*y>=F(15,4):
            assert x**3+y**3<=-F(15,4)
            assert F(55,8)+x**3+y**3<F(9,2)
            counts['two_root_scalar_profiles']+=1
# Previous abstract rank-two positive control has inconsistent diagonal residues.
norms=[F(3,4),F(11,4),F(3,4)]
for a in (2,3):
    assert (norms[1]-norms[0])%(4*(a-1))!=0
    counts['quarter_lattice_control_checks']+=1
print(json.dumps(counts,indent=2,sort_keys=True))
