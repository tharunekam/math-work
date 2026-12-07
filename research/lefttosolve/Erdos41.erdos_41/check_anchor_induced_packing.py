"""Exhaustive subrows, ordered bin counts, disjoint partitions, and adversarial anchor deletions."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
import json

from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form


def audit(row, H, s, mask):
    n=len(row)
    triples=list(combinations(range(n),3))
    bins={t:(sum(row[i] for i in t)%s, sum(row[i] for i in t)//(H*s)) for t in triples}
    current=sorted(set(bins.values()))
    within=[(a,b) for a,b in combinations(triples,2) if bins[a]==bins[b]]
    B=len(current)
    missing=[]
    keep=[]
    for i,(a,b) in enumerate(within):
        if set(a).intersection(b):
            continue
        if mask and (i*i+7*i+2) % mask < mask//2:
            missing.append((a,b))
        else:
            keep.append([int(k in a)-int(k in b) for k in range(n)])
    L=hermite_normal_form(Matrix(keep).T if keep else zeros(n,0))
    anchors=[]
    coords=eye(n)
    for i in range(n):
        ext=hermite_normal_form(L.row_join(coords[:,i]))
        if ext!=L:
            anchors.append(i)
            L=ext
    assert L==coords
    m=len(anchors)
    A=set(anchors)
    J=len(missing)
    M=comb(m,3)
    assert M*(M-B)<=2*B*(72*H*m*m+J)
    if not J:assert m<=3*B+2
    count_pairs=sum(set(a).union(b)<=A for a,b in missing)
    actual=sum(set(a).union(b)<=A and set(a).isdisjoint(b) for a,b in within)
    assert actual==count_pairs
    l=m//3
    if l>=2:
        assert 2*B*(l-1)*J>=comb(m,3)*comb(m-3,3)*max(l-B,0)
        # m<=8, so two disjoint groups form the entire unordered partition of the selected positions.
        assert l==2
        matchings=[(t,v) for t,v in combinations(combinations(anchors,3),2) if set(t).isdisjoint(v)]
        assert len(matchings)*2==comb(m,3)*comb(m-3,3)
        assert sum(bins[t]==bins[v] for t,v in matchings)==actual
    return (len(within),len(keep),J,m,actual,m>=6)


def main():
    source=(0,1,4,26,38,83,126,300)
    sums=list(map(sum,combinations_with_replacement(source,3)))
    assert len(sums)==len(set(sums))
    totals=Counter()
    for size in (5,6,7,8):
        for row in combinations(source,size):
            for H,s in ((5,3),(13,2),(101,1),(400,1)):
                for mask in (0,7,11):
                    pairs,kept,deleted,m,actual,match=audit(row,H,s,mask)
                    totals.update(subrowGraphs=1, allWithinBinPairs=pairs,
                                  survivingPrimitiveEdges=kept,deletedPrimitiveEdges=deleted,
                                  deletedAnchorPairs=actual, partitionLawsChecked=match,
                                  zeroDeletionBounds=(deleted==0))
    print(json.dumps(dict(totals),indent=2))


if __name__=='__main__':
    main()
