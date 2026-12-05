#!/usr/bin/env python3
"""Replay the endpoint identities on literal oriented simplices in random vertex orders."""
from itertools import pairwise
import json
import random

def coefficient(facet, subface):
    gone=set(facet)-set(subface)
    assert len(gone)==1 and set(subface)<set(facet)
    return (-1)**facet.index(gone.pop())

def verify(d, nloop_r, nloop_s, cross, rng):
    ridge_base=list(range(d-1))
    r,s=d-1,d
    next_label=d+1
    corridors=[]
    for a,b,count in ((r,r,nloop_r),(s,s,nloop_s),(r,s,cross)):
        for _ in range(count):
            interior=range(next_label,next_label+rng.randrange(2,6))
            next_label=interior.stop
            corridors.append([a,*interior,b])
    labels=list(range(next_label));rng.shuffle(labels)
    face=lambda vs:tuple(sorted(labels[v] for v in vs))
    base=face(ridge_base)
    singular={v:face([*ridge_base,v]) for v in (r,s)}
    top_seen=set()
    total_folds=0
    for vertices in corridors:
        tops=[face([*ridge_base,a,b]) for a,b in pairwise(vertices)]
        assert all(x not in top_seen for x in tops);top_seen.update(tops)
        orientations=[rng.choice((-1,1))]
        for i,v in enumerate(vertices[1:-1]):
            ridge=face([*ridge_base,v])
            orientations.append(-orientations[-1]*coefficient(tops[i],ridge)*coefficient(tops[i+1],ridge))
        a,b=vertices[0],vertices[-1]
        left=orientations[0]*coefficient(tops[0],singular[a])
        right=orientations[-1]*coefficient(tops[-1],singular[b])
        assert coefficient(singular[a],base)*left+coefficient(singular[b],base)*right==0
        if a==b:
            assert left+right==0
            total_folds+=1
    assert total_folds==nloop_r+nloop_s
    return len(top_seen),total_folds

if __name__=="__main__":
    rng=random.Random(364725)
    cases=chambers=folds=0
    for dim in range(2,8):
        for r in range(1,7):
            for s in range(1,6):
                for cross in (1,3,5,7):
                    for _ in range(4):
                        c,f=verify(dim,r,s,cross,rng)
                        cases+=1;chambers+=c;folds+=f
    print(json.dumps(dict(cases=cases,oriented_chambers=chambers,fold_pairs=folds),indent=2))
