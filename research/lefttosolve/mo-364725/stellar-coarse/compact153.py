"""Build the 24-vertex capped torus of an involution of a 3-fold Moore disk."""
from itertools import combinations
import json
import sys


def compact_model():
    # The cyclic 9-gon boundary maps monotonically to the three base vertices.
    # Each sector center sees consecutive, mutually distinct base labels.
    sectors=((0,1),(2,3),(4,),(5,6),(7,8))
    inside=lambda j:3+j%5
    fiber=set()
    def put(a,b,c):
        t=tuple(sorted((a,b,c)))
        assert len(set(t))==3 and t not in fiber
        fiber.add(t)
    for j,edges in enumerate(sectors):
        for i in edges:
            put(i%3,(i+1)%3,inside(j))
        put(edges[0]%3,inside(j-1),inside(j))
    # Reflection fixes sector two, so the pentagon fan based there is invariant.
    for j in (3,4,0):
        put(inside(2),inside(j),inside(j+1))
    def reflection(v):
        return (-v)%3 if v<3 else inside(4-(v-3))
    assert len(fiber)==17 and all(tuple(sorted(reflection(v) for v in t)) in fiber for t in fiber)
    top=set()
    for slab in range(3):
        lower=lambda v:8*slab+v
        upper=lambda v:8*((slab+1)%3)+(reflection(v) if slab==2 else v)
        for t in sorted(fiber):
            for pivot in range(3):
                vertices=[lower(v) for v in t[:pivot+1]]+[upper(v) for v in t[pivot:]]
                simplex=tuple(sorted(vertices))
                assert len(set(simplex))==4 and simplex not in top
                top.add(simplex)
    fixed=inside(2)
    cap=(fixed,8+fixed,16+fixed)
    assert len(top)==153
    assert cap not in {r for t in top for r in combinations(t,3)}
    assert set(combinations(cap,2))<={r for t in top for r in combinations(t,2)}
    return sorted(top),cap,sorted(fiber)


if __name__=="__main__":
    top,cap,fiber=compact_model()
    json.dump(top,sys.stdout,separators=(",",":"))
