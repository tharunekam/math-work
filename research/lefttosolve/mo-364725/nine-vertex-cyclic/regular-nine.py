#!/usr/bin/env python3
"""Exhaust every tetrahedron family invariant under either regular group of order nine."""
import json
from collections import Counter
from enumerate import (TETRAHEDRA, TET_ID, TET_BOUNDARY,
                       CHARTS, TRI_BOUNDARY, cone_minor, rank_mod_two)


def translate(x,t,mode):
    if mode == "cyclic":
        return (x+t)%9
    return 3*((x//3+t//3)%3)+(x%3+t%3)%3


def orbits(mode):
    gs = {tuple(sorted({TET_ID[tuple(sorted(translate(v,t,mode) for v in face))]
                        for t in range(9)})) for face in TETRAHEDRA}
    assert len(gs)==14 and all(len(g)==9 for g in gs)
    return sorted(gs)


def inspect(mask, groups):
    ids = [j for i,g in enumerate(groups) if mask>>i & 1 for j in g]
    n = len(ids)
    if n>56: return "top_dimension"
    if rank_mod_two(CHARTS[8][0][i] for i in ids)<n: return "top_kernel_mod2"
    ts = {t for j in ids for t in TET_BOUNDARY[j]}
    if len(ts)>28+n: return "triangle_count"
    if len(ts)-rank_mod_two(TRI_BOUNDARY[j] for j in ts)>n: return "middle_homology_mod2"
    if cone_minor(sum(1<<i for i in ids),8) is not None: return "cone"
    raise ValueError(f"unresolved regular action at mask {mask}")


out={}
for group in ("cyclic","elementary_abelian"):
    blocks=orbits(group)
    counts=Counter()
    for mask in range(1<<14):
        counts[inspect(mask,blocks)] += 1
    assert sum(counts.values())==1<<14
    out[group]=dict(sorted(counts.items()))
print(json.dumps(out,separators=(",",":")))
