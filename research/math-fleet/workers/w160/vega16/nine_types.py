"""Classify nine-vertex residual supports by exact graph isomorphism."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from pathlib import Path
import json
from model import NEIGHBORS,vertices


def canonical(s):
    vs=list(vertices(s))
    classes=[vs]
    while True:
        refined=[]
        masks=[sum(1<<x for x in c) for c in classes]
        for c in classes:
            buckets=defaultdict(list)
            for i in c:buckets[tuple((NEIGHBORS[i]&m).bit_count() for m in masks)].append(i)
            refined.extend(buckets[t] for t in sorted(buckets))
        if len(refined)==len(classes):break
        classes=refined
    best=None;order=None
    for parts in product(*(permutations(c) for c in classes)):
        vs=[q for p in parts for q in p]
        word=sum(1<<k for k,(i,j) in enumerate(combinations(vs,2)) if NEIGHBORS[i]>>j&1)
        if best is None or word<best:best=word;order=vs
    return best,order

def run():
    here=Path(__file__).parent
    sup=json.loads((here/'support-homomorphisms.json').read_text())['maximal_homomorphic_masks']
    folds=[q['mask'] for q in sup];groups=defaultdict(list)
    P=[(1<<i)|(1<<j) for i,j in [(8,9),(11,12),(9,14),(12,15)]]
    for vs in combinations(range(16),9):
        m=sum(1<<i for i in vs)
        if not m&255 or not all(m&g for g in P) or any(m&h==m for h in folds):continue
        key,order=canonical(m)
        groups[key].append((m,order))
    return [{'adjacency_bits':k,'instances':len(v),'representative':list(v[0]),'edges':k.bit_count()}
            for k,v in sorted(groups.items())]

if __name__=='__main__':print(json.dumps(run(),indent=2))
