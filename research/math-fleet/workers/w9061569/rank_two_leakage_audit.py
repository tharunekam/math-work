"""Exact rank-two full-pair leakage controls. All ranks are rational/integer."""
import itertools as it
import json
from collections import Counter
import networkx as nx
import numpy as np

counts=Counter(); examples={}

def support_classes(T):
    active=list(np.flatnonzero(np.any(T,axis=0))); groups=[]
    for i in active:
        for group in groups:
            if T[i,group[0]]==0:
                group.append(i);break
        else:groups.append([i])
    for g in groups:
        for i,j in it.product(g,g):assert T[i,j]==0
    for g,h in it.combinations(groups,2):
        for i,j in it.product(g,h):assert T[i,j]!=0 and T[j,i]!=0
    assert 2<=len(groups)<=3
    return groups

def rank_two(T):
    loc=np.argwhere(T!=0)
    if not len(loc):return False
    i,j=loc[0]
    # The (i,j) principal minor is invertible, with determinant +/-1.
    return np.array_equal(T, np.outer(T[:,i],T[j,:])*T[j,i]+np.outer(T[:,j],T[i,:])*T[i,j])

# Exhaust all symmetric supports with even degrees through order five and
# every independent choice of balanced signs in their columns.
for n in range(2,6):
    edges=list(it.combinations(range(n),2))
    for mask in range(1,1<<len(edges)):
        neigh=[[] for _ in range(n)]
        for k,(i,j) in enumerate(edges):
            if mask>>k&1:neigh[i].append(j);neigh[j].append(i)
        if any(len(v)%2 for v in neigh):continue
        choices=[list(it.combinations(v,len(v)//2)) for v in neigh]
        for pos in it.product(*choices):
            T=np.zeros((n,n),dtype=np.int64)
            for j,v in enumerate(neigh):
                T[v,j]=-1;T[list(pos[j]),j]=1
            counts['balanced_signed_matrices']+=1
            if not rank_two(T):continue
            groups=support_classes(T)
            counts['rank_two_signed_matrices']+=1
            counts['rank_two_classes_'+str(len(groups))]+=1

# Actual graph controls.
def signed_cube_lift(d):
    G=nx.Graph();G.add_nodes_from(range(2**(d+1)))
    for v in range(2**d):
        for i in range(d):
            u=v^(1<<i);sign=(v&((1<<i)-1)).bit_count()%2
            for b in range(2):G.add_edge(2*v+b,2*u+(b^sign))
    return G

def matrices(A,pairs):
    n=len(A);r=len(pairs);P=A@A;d=int(A.sum(axis=1)[0]);Z=np.zeros((n,r),dtype=np.int64);U=Z.copy()
    for i,(a,b) in enumerate(pairs):Z[a,i]=1;Z[b,i]=-1;U[a,i]=U[b,i]=1
    assert np.array_equal(P@Z,d*Z)
    T=U.T@A@Z;C2=Z.T@A@Z
    M=(U.T@(P-d*np.eye(n,dtype=np.int64))@U)//4
    assert np.array_equal(M@T,np.zeros((r,r),dtype=np.int64))
    assert np.all(np.diag(T)==0) and np.array_equal(T!=0,T.T!=0)
    assert np.all(T.sum(axis=0)==0)
    return T,C2,M

def check(G,pairs):
    n=len(G);A=nx.to_numpy_array(G,nodelist=range(n),dtype=np.int64);P=A@A;d=int(min(A.sum(axis=1)))
    assert np.all(A.sum(axis=1)==d) and np.max(P-np.diag(np.diag(P)))<=1
    T,C2,M=matrices(A,pairs);counts['actual_pairings']+=1
    if not rank_two(T):return
    groups=support_classes(T);counts['actual_rank_two']+=1
    counts['actual_rank_two_classes_'+str(len(groups))]+=1
    f=sum(map(len,groups));active=set(it.chain.from_iterable(groups));clean=set(range(len(pairs)))-active
    # Check the exact clean-neighbor bound, not merely its asymptotic consequence.
    for i in active:
        for k in np.flatnonzero(T[:,i]):
            a=sum(abs(C2[i,j])==2 for j in clean)
            assert a<=2*(np.count_nonzero(T[k])-1)
    if f<=6:
        assert d<=3*f-4<=14;return
    big=max(groups,key=len);assert len(big)>=3
    B,C=sorted(active-set(big));assert np.array_equal(M[:,B],M[:,C])
    assert all(C2[B,j]==C2[C,j]==0 for j in clean)
    # Orient the two complementary pairs so their single-edge destinations agree.
    pB=list(pairs[B]);pC=list(pairs[C]);i=big[0]
    if T[i,B]!=T[i,C]:pC.reverse()
    new=list(pairs);new[B]=(pB[0],pC[0]);new[C]=(pB[1],pC[1]);newT,_,_=matrices(A,new)
    assert not np.any(newT)
    counts['actual_large_support_repair']+=1
    examples.setdefault('large_support_repair',{'degree':d,'order':n,'support_classes':list(map(len,groups)),'before':pairs,'after':new})

for d in [2,3,4,5]:
    G=signed_cube_lift(d);pairs=[(2*i,2*i+1) for i in range(2**d)];check(G,pairs)
    if d==4:
        # Antipodal base fibers have the same two-walk neighborhood. Re-pair
        # the four genuine leave twins, then recover an equitable pairing.
        for i in range(8):
            j=15-i
            for flip in [0,1]:
                new=list(pairs);new[i]=(2*i,2*j+flip);new[j]=(2*i+1,2*j+1-flip);check(G,new)
# Full pairings of a genuine matching graph; nontrivial three-class controls.
for n in [4,6,8]:
    G=nx.Graph();G.add_edges_from((i,i+1) for i in range(0,n,2))
    def all_pairs(v):
        if not v:yield [];return
        for i in range(1,len(v)):
            for p in all_pairs(v[1:i]+v[i+1:]):yield [(v[0],v[i])]+p
    for p in all_pairs(list(range(n))):check(G,p)
assert counts['actual_large_support_repair'] and counts['actual_rank_two_classes_3']
print(json.dumps({'counts':dict(sorted(counts.items())), 'examples':examples},sort_keys=True,indent=2))
