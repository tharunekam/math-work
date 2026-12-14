import json
from fractions import Fraction as F
from itertools import combinations, product
import networkx as nx
import numpy as np

C=F(25,18); V0=F(7,25); M=F(41209,390625); D=F(9,12500)
E=D/M; LO=F(9,20); HI=F(6659,12500); Z=F(9,250); EN=F(26,125)
counts=dict(graphs=0,irregular=0,induced_odd_trace=0,strict_triangle_controls=0,
            pointwise=0,contact_equalities=0,block_ledgers=0,over_half_rank=0,
            commuting_contractions=0,sign_count_profiles=0,integer_gap_checks=0,
            integer_low_cases=0,integer_high_cases=0)
def q(s): return F(19,10)*s-F(9,10)*s**3
def delta(s): return F(11,8)*s*s-F(3,8)*s**4-max(0,C*s-C+1)
for i in range(10001):
    s=F(i,10000); err=F(s>V0)-q(s)
    assert err*err<=F(8,3)*delta(s)
    counts['pointwise']+=1
    counts['contact_equalities']+=int(err==0 and delta(s)==0)
assert (F(8,3)*F(423,1000)*D)<F(29,1000)**2
assert E<F(7,1000)
assert F(31,200)**2>F(8,3)*F(9,1000)
assert F(31,200)+F(9,1000)/M<F(1,4)
# Each graph control checks the exact odd induced trace bound, not asymptotic spectral realizability.
for G in nx.graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    A=nx.to_numpy_array(G,dtype=np.int64); A2=A@A
    if np.any(A2-np.diag(np.diag(A2))>1): continue
    counts['graphs']+=1; counts['irregular']+=int(len(set(A.sum(1)))>1)
    for mask in range(1,1<<n):
        ix=[i for i in range(n) if mask>>i&1]; H=A[np.ix_(ix,ix)]
        tr=int(np.trace(H@H@H)); deg=int(H.sum())
        tri=sum(int(H[i,j]*H[j,k]*H[k,i]) for i,j,k in combinations(range(len(ix)),3))
        assert tr==6*tri and 0<=tr<=deg
        counts['induced_odd_trace']+=1; counts['strict_triangle_controls']+=int(tr>0)
# Exact canonical U-invariant blocks: for each a in (-1,1), U-sign + and -
# have K-eigenvalues 1+a and 1-a. Intersection lines and kernel lines are explicit.
for i,j,sg,kern,inter in product(range(-10,11),range(-10,11),(-1,1),range(3),range(3)):
    a,b=F(i,11),F(j,11)
    blocks=[a,b]; ks=[]; us=[]; comp=list(blocks)
    for z in blocks: ks += [1+z,1-z]; us += [1,-1]
    ks += [F(0)]*kern+[F(2)]*inter; us += [sg]*kern+[-sg]*inter
    comp += [F(-sg)]*inter
    rank=len(comp); N=len(ks)
    W=[int(k<F(18,25)) for k in ks]
    signedW=sum(u*w for u,w in zip(us,W))
    counted=sum((1 if a>0 else -1) for a in comp if abs(a)>V0)
    assert signedW==sum(us)-counted
    errors=[(F((a>V0))-F((a<-V0)))-q(a) for a in comp]
    S=sum(delta(abs(a)) for a in comp)
    assert sum(errors)**2<=F(8,3)*rank*S
    counts['block_ledgers']+=1; counts['over_half_rank']+=int(2*rank>N)
    for t1,t2 in [(F(0),F(1)),(F(1,2),F(1,3)),(F(1),F(1))]:
        ts=[t1 if u>0 else t2 for u in us]
        es=[1-t if w else t for t,w in zip(ts,W)]
        var=sum(abs(1-C*k)*e for k,e in zip(ks,es))
        assert abs(sum(u*(t-w) for u,t,w in zip(us,ts,W)))<=sum(es)
        assert M*sum(es)<=S+var
        counts['commuting_contractions']+=1
# Exact asymptotic scalar count ledgers (not graph realizations).
for i,j in product(range(101),range(101)):
    t=LO+(HI-LO)*F(i,100); z=-Z+2*Z*F(j,100)
    hp,hn=(t+z)/2,(t-z)/2; lp,ln=(1-t-z)/2,(1-t+z)/2
    assert min(hp,hn)-4*E>=F(179,1000)
    assert min(lp,ln)-4*E>=F(188,1000)
    assert t-F(8,7)*E-EN/F(33,16)>=F(341,1000)
    assert 1-t-16*E>=F(341,1000)
    assert min(hp,hn)-F(8,7)*E-EN/F(33,16)>=F(98,1000)
    assert min(lp,ln)-16*E>=F(98,1000)
    counts['sign_count_profiles']+=1
# Integer magnitude gap in the limiting lattice: f=4*(integer-r)^2, r in [0,1/2].
for i in range(1001):
    r=F(i,2000)
    for k in range(-5,6):
        f=4*(k-r)**2
        if r<=F(1,8):
            if k==0: assert f<=F(1,16)
            else: assert f>=F(49,16) and f-1>=F(33,16)
            counts['integer_high_cases']+=1
        else:
            assert f>F(1,16)
            counts['integer_low_cases']+=1
        counts['integer_gap_checks']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
