"""Exhaust the independent sixteen tuple coordinates used by a local flag score."""
import json
from coefficients import DATA, EDGE, F, G, M1, M2, ROOT_PAIRS, ROOT_TRIPLES, f, form, g, g0


def matrix_score(root,x,y):
    if root==1:
        X=f(F[x]) if x in F else (0,)*4
        Y=f(F[y]) if y in F else (0,)*4
        return 3*form(M1,X,Y)
    if root==3:
        X=g(G[x]) if x in G else (0,)*5
        Y=g(G[y]) if y in G else (0,)*5
        a=g0(G[x]) if x in G else 0
        b=g0(G[y]) if y in G else 0
        return 36*a*b + 3*form(M2,X,Y)
    return 0


def encode(root,x,y):
    mask=sum(EDGE[t] for i,t in enumerate(ROOT_TRIPLES) if root>>i&1)
    for vertex,extension in ((4,x),(5,y)):
        mask+=sum(EDGE[(a,b,vertex)] for i,(a,b) in enumerate(ROOT_PAIRS) if extension>>i&1)
    return mask


counts={}
examples={}
bounds={}
for root in range(16):
    for x in range(64):
        for y in range(64):
            corr=matrix_score(root,x,y)
            score=8*(9*(root&1)-4)*(1-((x>>2)&1))-corr
            counts[score]=counts.get(score,0)+1
            if score not in examples:
                examples[score]=dict(root=root,first_extension=x,second_extension=y,mask=encode(root,x,y))
            low,high=bounds.get(root,(corr,corr))
            bounds[root]=min(low,corr),max(high,corr)
assert (min(counts),max(counts))==(-537,289)
r=dict(independent_bit_configurations=sum(counts.values()),unrestricted_twenty_bit_masks=16*sum(counts.values()),
       correction_ranges=bounds, extrema={score:dict(examples[score],occurrences=16*counts[score]) for score in (min(counts),max(counts))})
print(json.dumps(r,indent=2))
