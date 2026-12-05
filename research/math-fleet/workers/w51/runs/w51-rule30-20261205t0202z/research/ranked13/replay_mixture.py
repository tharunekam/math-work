"""Scalar replay of the gap relation, using tuples of physical sites and set-valued outputs."""

import json
from pathlib import Path
from functools import lru_cache

from check_mixture import first_ten, image, bits, ODD, CORE

ROOT = Path(__file__).resolve().parent
WINDOWS = tuple(tuple(bool(x>>j & 1) for j in range(8)) for x in range(256))
INDEX = {row:x for x,row in enumerate(WINDOWS)}


@lru_cache(None)
def evolve(w, row, exterior):
    cells=(w,*row,exterior)
    return tuple(a != (b or c) for a,b,c in zip(cells,cells[1:],cells[2:]))


def replay(start):
    paths={(WINDOWS[start],0)}
    for k,c in enumerate(CORE+"0000"):
        wall=c=='1'
        paths={(evolve(wall,row,z), w|((wall or row[0])<<k))
               for row,w in paths for z in (False,True)}
    packed=first_ten(start)
    snapshots={}
    for q in range(4,27):
        reference={(WINDOWS[y],w) for w,ends in packed for y in bits(ends)}
        assert reference == paths
        assert all(row[0] for row,_ in paths)
        if q in (22,26): snapshots[q]=paths
        paths={(evolve(False,row,z),w) for row,w in paths for z in (False,True)}
        packed=tuple((w,image(ends,0)) for w,ends in packed)
    assert snapshots[22] == snapshots[26]


if __name__ == "__main__":
    for start in range(256):replay(start)
    print(json.dumps({'starts':256, 'gap_counts_per_start_compared':23,
                      'transition_relation_comparisons':256*23,
                      'scalar_equals_packed':True, 'gap_22_equals_gap_26_in_each_case':True}))
