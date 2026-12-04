"""Exhaustively compare two normalized projective cross ratios on up to eight generic marks."""
from fractions import Fraction
from itertools import combinations,permutations
from pathlib import Path
import json

def ratio(seq,edges):
    a,b,c,d=seq;e=[0]*len(edges);sign=1
    for i,j,v in ((a,c,1),(b,d,1),(a,d,-1),(b,c,-1)):
        if i>j:sign=-sign
        e[edges.index(tuple(sorted((i,j))))]+=v
    return sign,tuple(e)

def evalone(r,es):
    s,e=r
    for v,(i,j) in zip(e,es):
        s*=Fraction(j-i)**v
    return s

def check(n=8):
    es=list(combinations(range(n),2));rat={}
    for q in combinations(range(n),4):
        rows={ratio(p,es) for p in permutations(q)};assert len(rows)==6
        for r in rows:assert r not in rat;rat[r]=q
    pairs=mixed=compatible=positive=0
    for a,b in combinations(rat,2):
        pairs+=1
        w=(-a[0]*b[0],tuple(x-y for x,y in zip(a[1],b[1])))
        if w not in rat:continue
        compatible+=1;mixed+=rat[a]!=rat[b]
        positive+=evalone(a,es)<0 and evalone(b,es)<0
    assert not mixed and not positive
    return dict(labels=n,normalized_cross_ratios=len(rat),normalized_pairs=pairs,compatible_unordered_pairs=compatible,compatible_distinct_label_sets=mixed,compatible_simultaneously_negative=positive,real_ordering_scope='All generic orders follow by permutation symmetry. At special real configurations the interval sign patterns persist.')
if __name__=='__main__':
    out=check();Path(__file__).with_name('cross-ratio-control.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
