#!/usr/bin/env python3
"""Check the right-join shuffle and physical boundary on all pairs of faces."""
import json,random

def subsets(mask):
    while mask:
        bit=mask & -mask
        yield bit
        mask ^= bit

def boundary(z,ground):
    return [sum((-1)**((t & (v-1)).bit_count())*z[t|v] for v in subsets(ground^t))
            for t in range(ground+1)]

def shuffle(f,t):
    return (-1)**sum((f & (v-1)).bit_count() for v in subsets(t))

def check():
    rng=random.Random(364725);pairs=disjoint=0
    for m in range(1,10):
        ground=(1<<m)-1
        weights=[[rng.randrange(-7,8) for _ in range(ground+1)] for _ in range(3)]
        boundaries=[boundary(z,ground) for z in weights]
        for f in range(ground+1):
            signs=[0 if f&t else shuffle(f,t) for t in range(ground+1)]
            for z,bz in zip(weights,boundaries):
                local=[signs[t]*z[f|t] for t in range(ground+1)]
                res=boundary(local,ground)
                assert all(res[t]==signs[t]*bz[f|t] for t in range(ground+1))
                pairs+=ground+1
                disjoint+=1<<(m-f.bit_count())
    print(json.dumps(dict(face_pairs=pairs,disjoint_face_pairs=disjoint,
                          max_ground=9,integer_chains_per_ground=3),indent=2))

if __name__=="__main__":
    check()
