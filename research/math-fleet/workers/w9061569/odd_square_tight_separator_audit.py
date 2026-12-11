#!/usr/bin/env python3
"""Exact partial-graph tests for the local matching separator barrier.
No full hollow saturated high-mean witness is assumed to exist.
"""
import json
from collections import Counter
from itertools import combinations
import numpy as np
import networkx as nx

counts = Counter()
examples = {}

def verify(X, Y, R):
    m = R.shape[0]
    edges = [tuple(map(int,np.flatnonzero(R[:,u]))) for u in range(R.shape[1])]
    assert all(len(e)==2 for e in edges)
    G = nx.MultiGraph(); G.add_nodes_from(range(m)); G.add_edges_from(edges)
    for k in range(1,m):
        for cut in combinations(range(m),k):
            remain = G.subgraph(set(range(m))-set(cut))
            comps = [set(c) for c in nx.connected_components(remain)]
            odd = [c for c in comps if len(c)%2]
            O = set().union(*odd)
            for b in cut:
                hb = np.flatnonzero(Y[:,b])
                if not len(hb):continue
                assert len(odd)<=k
                counts['separator_label_checks']+=1
                if len(odd)==k:
                    for h in hb:
                        partner=set(map(int,np.flatnonzero(Y[h])))-{b}
                        assert len(partner)==1 and partner<=O
                        counts['tight_separator_partner_checks']+=1
                    counts['tight_separator_labels']+=1
            if len(odd)==k:
                even = set().union(*(c for c in comps if len(c)%2==0))
                S=set(cut)
                for u,edge in enumerate(edges):
                    ends=set(edge); inc=len(ends&S)
                    if inc!=2 and not (inc==1 and bool(ends&even)):continue
                    hu=np.flatnonzero(X[:,u]); t=len(hu)
                    assert np.all(Y[hu].sum(1)==2)
                    forbidden=S|ends
                    assert not np.any(Y[np.ix_(hu,sorted(forbidden))])
                    assert np.all(Y[hu].sum(0)<=1)
                    assert 2*t<=m-2-k+inc
                    counts['forbidden_edge_capacity_checks']+=1
                    counts['positive_forbidden_edge_controls']+=int(t>0)
                    if inc==2 and k==2:
                        assert all(len(c)>=t for c in odd)
                        for h in hu:
                            assert all(len(c&set(np.flatnonzero(Y[h])))==1 for c in odd)
                        counts['two_label_internal_checks']+=1
                        counts['positive_two_label_internal_checks']+=int(t>0)
            if k!=1 or not nx.is_connected(G) or len(comps)<2:continue
            b=cut[0]
            if not np.any(Y[:,b]):continue
            assert len(odd)==1
            O=odd[0]
            for comp in comps:
                if comp==O:continue
                mask=np.zeros(m,dtype=np.int64);mask[list(comp)]=1
                rc=(R.T@mask==1); yc=(Y@mask==1)
                cross=X@rc.astype(np.int64)
                assert np.all(cross<=1) and np.array_equal(cross,yc.astype(np.int64))
                for h in np.flatnonzero(yc):
                    pair=set(map(int,np.flatnonzero(Y[h])))
                    assert len(pair&comp)==1 and len(pair&O)==1
                assert int(yc.sum())==int(X[:,rc].sum())
                counts['articulation_even_component_checks']+=1
                if np.any(yc):
                    counts['positive_articulation_crossing_checks']+=1
                    examples.setdefault('partial_articulation',{'labels':m,'cut_vertex':b,'odd_component':sorted(O),'even_component':sorted(comp),'cross_R':int(rc.sum()),'cross_Y':int(yc.sum()),'edges':edges,'X':X.tolist(),'Y':Y.tolist()})

for G in nx.graph_atlas_g():
    n=len(G)
    if n<4:continue
    A=nx.to_numpy_array(G,dtype=np.int64);P=A@A;g=A.sum(1)
    if np.any((P-np.diag(g))>1):continue
    L=np.ones_like(A)+np.diag(g-1)-P
    counts['genuine_C4_free_graphs']+=1
    for m in (2,3,4):
        if m>=n-1:continue
        for M in combinations(range(n),m):
            outside=sorted(set(range(n))-set(M)); eligible=[u for u in outside if L[list(M),u].sum()==2]
            for k in range(1,min(len(eligible),len(outside)-1)+1):
                for C in combinations(eligible,k):
                    H=sorted(set(outside)-set(C)); R=L[np.ix_(M,C)];X=A[np.ix_(H,C)];Y=A[np.ix_(H,M)]
                    good=np.flatnonzero(((Y+X@R.T)==1).all(1)&((Y.sum(1)==0)|(Y.sum(1)==2)))
                    if not len(good):continue
                    counts['partial_hollow_controls']+=1
                    verify(X[good],Y[good],R)

# Explicit positive hollow articulation control with four labels, three lows,
# three high rows. It satisfies the matching/zero-codegree hypotheses, not
# the saturated regular degrees.
Y=np.array([[1,1,0,0],[1,0,0,1],[0,0,1,1]],dtype=np.int64)
X=np.array([[0,0,1],[0,1,0],[1,0,0]],dtype=np.int64)
R=np.array([[1,0,0],[1,1,0],[0,1,1],[0,0,1]],dtype=np.int64)
B=np.concatenate((Y,X),axis=1)
A=np.block([[np.zeros((3,3),dtype=np.int64),B],[B.T,np.zeros((7,7),dtype=np.int64)]])
P=A@A; assert np.max(P-np.diag(A.sum(1)))<=1
assert np.array_equal(1-P[3:7,7:],R)
assert np.array_equal(Y+X@R.T,np.ones_like(Y))
verify(X,Y,R)
counts['explicit_positive_hollow_articulation_controls']+=1

# Scalar conditions for the exact saturated articulation profile.
for a in range(2,201):
    for s in range(2,2*a+2,2):
        for e in (2,4,2*a-2):
            if e<=0:continue
            if a*e+e<=s*e and 2*a+1-s>=a:
                assert s==a+1 and a%2==1
                counts['feasible_articulation_size_controls']+=1
            counts['articulation_size_checks']+=1
# Scalar forbidden-edge bound on each possible tight separator size.
for a in range(2,501):
    for k in range(1,a+2):
        for inc in (1,2):
            if inc>k:continue
            cap=(2*a-k+inc)//2
            assert (cap>=a)==(k<=inc)
            counts['forbidden_capacity_scalar_checks']+=1
print(json.dumps({'all_checks_passed':True,'counts':dict(sorted(counts.items())),'examples':examples,'scope':'Actual hollow C4-free graphs with partial label matching geometry and exact scalar size checks; no full saturated articulation witness.'},indent=2))
