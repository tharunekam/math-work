#!/usr/bin/env python3
"""Compare the determinant-strip k=5 check with the separate quadratic/Worley implementation."""
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path

import complete_directions_v3 as v3

folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parent/'a'))
import k5_coverage_check as old

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

S=10**145
qmax=10**60
rows=[]
for a,b in old.RATIOS:
    L=v3.root_bracket(a,b,5,S)
    lo,hi=old.root_enclosure(a,b,150)
    old_directions=old.necessary_directions(old.convergents(old.prefix_for_interval(lo,hi)),qmax)
    new_directions=set(v3.directions(5,L,S,qmax,Counter()))
    roots_old=set()
    roots_new=set()
    for p,q in old_directions|new_directions:
        roots=[d for d in old.all_scales(a,b,p,q) if d*q>=3] if a*p**5<b*q**5 else []
        if (p,q) in old_directions:
            roots_old.update((p,q,d) for d in roots)
        if (p,q) in new_directions:
            actual=v3.scale_roots(5,a,b,p,q,L,S,v3.centered_data(5),Counter(),disjoint=False)
            assert roots==actual
            roots_new.update((p,q,d) for d in actual)
    assert roots_old==roots_new
    starts=sorted((d*q-3,d*p-3) for p,q,d in roots_new)
    assert all(0<=n<m<n+5 for n,m in starts)
    rows.append(dict(a=a,b=b,determinant=len(new_directions),worley=len(old_directions),
                     common=len(old_directions&new_directions),positive_centers_as_starts=starts))
assert sum(r['worley'] for r in rows)==5321
assert sum(len(r['positive_centers_as_starts']) for r in rows)==6
print(json.dumps(dict(qmax=qmax,root_digits=145,source_sha256=digest(Path(__file__)),
                      determinant_sha256=digest(Path(v3.__file__)),old_quad_sha256=digest(Path(old.__file__)),
                      per_ratio=rows,total_determinant=sum(r['determinant'] for r in rows),
                      total_worley=5321,positive_product_scale_count=6,disjoint_product_scale_count=0),indent=2))
