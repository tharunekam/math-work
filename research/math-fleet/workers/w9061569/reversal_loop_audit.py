"""Exact checks for the reversal quotient obstruction; no large graph realization claimed."""
import itertools as it
import json
from collections import Counter
import numpy as np
import networkx as nx

counts=Counter(); actual=[]; candidates=[]

def quotient_data(d):
    pairs=list(it.combinations(range(d),2)); m=len(pairs)
    M=np.zeros((m,d),dtype=np.int64)
    for i,e in enumerate(pairs): M[i,list(e)]=1
    return pairs,M

def test_cube(C):
    diag=np.diag(C)
    assert np.array_equal(np.diag(C@C@C)%2,(C@diag)%2)
    counts['binary_cube_diagonal']+=1

def actual_graph(g):
    A=nx.to_numpy_array(g,nodelist=sorted(g),dtype=np.int64)
    n=len(A); d=int(A.sum(1).min()); G=A@A
    if d<2 or n!=d*d+1 or np.any(G-np.diag(np.diag(G))>1): return
    L=(G==0).astype(np.int64);np.fill_diagonal(L,0)
    cliques=[c for c in it.combinations(range(n),d) if all(L[a,b] for a,b in it.combinations(c,2))]
    for cs in it.combinations(cliques,d):
        used=set(it.chain.from_iterable(cs))
        if len(used)!=d*d: continue
        z=next(iter(set(range(n))-used))
        Y=[next(v for v in c if L[z,v]) for c in cs]
        if set(np.flatnonzero(A[z]))!=set(Y): continue
        labels={}
        for i,j in it.permutations(range(d),2):
            edge=[(a,b) for a in cs[i] for b in cs[j] if L[a,b]]
            assert len(edge)==1
            labels[i,j]=edge[0][0]
        assert len(set(labels.values()))==d*(d-1)
        sigma=[]
        for c in cs:
            h=np.flatnonzero(A[:,list(c)].sum(1)==0)
            assert len(h)==1 and h[0] in Y
            sigma.append(Y.index(h[0]))
        P=np.eye(d,dtype=np.int64)[sigma]
        assert np.array_equal(P,P.T)
        if d%2==0: assert not np.any(np.diag(P))
        ordered=list(labels); ids=[labels[x] for x in ordered]; H=A[np.ix_(ids,ids)]
        R=np.eye(len(ids),dtype=np.int64)[[ordered.index((j,i)) for i,j in ordered]]
        assert np.array_equal(H@R,R@H)
        pairs,M=quotient_data(d)
        C=np.array([[A[labels[i,j],labels[k,l]]+A[labels[i,j],labels[l,k]] for k,l in pairs] for i,j in pairs])
        assert np.array_equal(C,C.T) and np.max(C)<=1
        assert np.all(C.sum(1)==d-1)
        assert np.array_equal(C@C,(d-1)*np.eye(len(C),dtype=np.int64)+2*np.ones_like(C)-M@M.T)
        assert np.array_equal(C@M,2*np.ones_like(M)-M@P)
        test_cube(C)
        assert np.array_equal((C@np.diag(C))%2,((d-1)*np.diag(C))%2)
        if d%2==0 and np.trace(C)==1:
            e=int(np.flatnonzero(np.diag(C))[0]); assert C[e].sum()==1
        counts['genuine_quotient_controls']+=1
        actual.append({'n':n,'d':d,'z':z,'loops':int(np.trace(C)),'sigma':sigma,'C':C.tolist()})

for g in nx.graph_atlas_g():
    if len(g): actual_graph(g)
actual_graph(nx.Graph([(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),(3,6),(3,9),(4,7),(5,6),(5,8),(8,9)]))

# All symmetric binary matrices of order 1..5 (including loops).
for n in range(1,6):
    upper=list(it.combinations_with_replacement(range(n),2))
    for bits in range(1<<len(upper)):
        C=np.zeros((n,n),dtype=np.int64)
        for j,(a,b) in enumerate(upper): C[a,b]=C[b,a]=(bits>>j)&1
        test_cube(C)

# All possible degree-three symmetric binary quotients on the six
# two-element subsets of four labels, including arbitrary loop sets.
# The matching of labels is fixed without loss of generality.
d=4; pairs,M=quotient_data(d); m=len(pairs); P=np.eye(d,dtype=np.int64)[[1,0,3,2]]
upper=list(it.combinations(range(m),2)); target=(d-1)*np.eye(m,dtype=np.int64)+2*np.ones((m,m),dtype=np.int64)-M@M.T
for bits in range(1<<len(upper)):
    C=np.zeros((m,m),dtype=np.int64)
    for j,(a,b) in enumerate(upper): C[a,b]=C[b,a]=(bits>>j)&1
    deficit=d-1-C.sum(1)
    if np.any(deficit<0) or np.any(deficit>1): continue
    np.fill_diagonal(C,deficit)
    counts['d4_degree_profiles']+=1
    loops=int(np.trace(C));counts['d4_unique_loop_profiles']+=int(loops==1)
    sq=np.array_equal(C@C,target);tr=np.array_equal(C@M,2*np.ones_like(M)-M@P)
    counts['d4_square_profiles']+=int(sq);counts['d4_transfer_profiles']+=int(tr)
    # The weaker modular transfer test is enough to force loop parity.
    msq=np.array_equal((C@C)%2,(np.eye(m,dtype=np.int64)+M@M.T)%2)
    mtr=np.array_equal((C@M)%2,(M@P)%2)
    if msq and mtr:
        counts['d4_joint_modular_profiles']+=1
        assert np.array_equal((C@np.diag(C))%2,np.diag(C))
        assert loops!=1
    if sq and tr:
        counts['d4_joint_integer_profiles']+=1
        candidates.append({'loops':loops,'C':C.tolist()})
        assert loops!=1

# Positive synthetic instances of the abstract modular hypotheses, with
# isolated unique loops or multiple loops and nonzero marked matrices.
for n in range(1,9):
    for t in range(n//2+1):
        perm=list(range(n))
        for j in range(t): perm[2*j],perm[2*j+1]=2*j+1,2*j
        C=np.eye(n,dtype=np.int64)[perm]
        S=np.eye(2*n,dtype=np.int64)[[j^1 for j in range(2*n)]]
        M=np.zeros((n,2*n),dtype=np.int64)
        for i in range(n):
            # Pair-identical rows on C-orbits, each supported on a full S-pair.
            r=min(i,perm[i]);M[i,2*r:2*r+2]=1
        assert np.array_equal((C@C)%2,(np.eye(n,dtype=np.int64)+M@M.T)%2)
        assert np.array_equal((C@M)%2,(M@S)%2)
        assert np.array_equal((C@np.diag(C))%2,np.diag(C))
        counts['synthetic_joint_positive']+=1
        counts['synthetic_unique_loop']+=int(np.trace(C)==1)
print(json.dumps({'counts':dict(counts),'genuine_controls':actual,'d4_joint_integer_controls':candidates,'scope':'All binary cube matrices through size 5, all d=4 degree-three quotient matrices, small actual graph controls, synthetic modular positive controls. No assertion of a large graph realization.'},indent=2,sort_keys=True))
