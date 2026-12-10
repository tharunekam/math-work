"""Exact arithmetic replay; graph controls test the second-order path inequality."""
import json
import networkx as nx
from itertools import combinations
from random import Random

rng = Random(552)
counts = dict(gap=0, moment=0, zero_vacancy=0, zero_capacity=0, high_vacancy=0,
              graphs=0, irregular=0, graph_path_checks=0, tight_nonempty=0)
examples = []
for u in range(8, 201):
    t = 2*u*(u-1)-2
    r = t//2-u
    b = t-u
    s = 1+t+t*b+2*(u-1)
    F = s-1-t-t*b
    K = s-t*t-1+u*b
    Q = lambda w: t*(t+1)+t*w*w+(2*(s-1)-2*t*t-3*t)*w
    assert t%2==0 and s%2==1 and 1<=s<=t*t+1
    assert r==u*u-2*u-1 and K==r+2*u-3 and F==2*(u-1)
    assert (b-u+1)*F+Q(u)-t*K+u*(t-2)==t-2
    assert Q(u)==2*r*(r+1)+2
    assert r>4*u-6 and r-2*u+4>3
    counts['moment']+=1
    for w in range(-3,2*u+4):
        g=2*Q(w)-(t-2*w)*(t-2*w+2)
        assert g==4+2*(t-2)*(w-u)*(w-u+1) and g>=4
        assert (g==4)==(w in (u-1,u))
        counts['gap']+=1
    valid=[]
    for n in range(r+u+2):
        l1=r*(n-u+1)+2*u-3
        l0=r+u-n-l1
        if l0>=0 and l1>=0: valid.append((n,l0,l1))
        counts['zero_vacancy']+=1
        if (r+2)*n<=3*r+u+1: assert n<=3
        counts['zero_capacity']+=1
        for k in (-1,1):
            l=r+u+1-n
            assert l!=r*(n-u+1)+3*u-3-k*n
            counts['high_vacancy']+=1
    assert valid==[(u-1,r-2*u+4,2*u-3)]
    if u in (8,9,12,20,50,100,200):
        examples.append(dict(u=u,t=t,s=s,minimum_gap=2,zero_demand=r-2*u+4))

# Use genuine C4-free atlas graphs; randomly partition vertices and check the
# two-step capacity between any vertex and any distinct target block.
for G in nx.graph_atlas_g():
    if len(G)<2 or any(len(set(G[a]) & set(G[b]))>1 for a,b in combinations(G,2)):
        continue
    counts['graphs']+=1
    counts['irregular']+=len({d for _,d in G.degree()})>1
    for _ in range(8):
        labels={v:rng.randrange(3) for v in G}
        parts=[{v for v in G if labels[v]==i} for i in range(3)]
        for y in G:
            for S in parts:
                if y in S: continue
                terms=[sum(len(set(G[x])&S) for x in G[y] if x in P) for P in parts]
                assert sum(terms)<=len(S)
                counts['graph_path_checks']+=1
                counts['tight_nonempty']+=bool(S and sum(terms)==len(S))
print(json.dumps(dict(all_passed=True,counts=counts,examples=examples),indent=2,sort_keys=True))
