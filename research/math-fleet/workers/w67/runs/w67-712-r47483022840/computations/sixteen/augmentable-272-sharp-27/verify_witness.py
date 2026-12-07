from itertools import combinations
from hashlib import sha256
from pathlib import Path
import json
import sys

d=Path(__file__).resolve().parent
info=json.loads((d/'witness.json').read_text())
w=info['ordinary_E273_word'];row=info['orientation_rows'];x,y,z=info['removed_triple'];h=info['exceptional_holes'];arcs=info['arcs']
T=set(t for t,b in zip(combinations(range(15),3),w,strict=True)if b=='1')
triple=tuple(sorted((x,y,z)))
assert len(T)==273 and triple in T and len(row)==15
assert all(any(t not in T for t in combinations(q,3))for q in combinations(range(15),4))
T.remove(triple)
assert all(not(r>>i&1) for i,r in enumerate(row))
assert all(not(row[i]>>j&1 and row[j]>>i&1)for i,j in combinations(range(15),2))
holes=0;forks=0
for t in combinations(range(15),3):
    isfork=any(all(row[v]>>k&1 for k in t if k!=v)for v in t)
    assert (not isfork)or t not in T
    forks+=isfork;holes+=not isfork and t not in T
assert holes==h==27 and sum(r.bit_count()for r in row)==arcs==76
print(json.dumps(dict(E272_edges=len(T),ordinary_E273_word=w,removed_triple=triple,orientation_rows=row,
                      arcs=arcs,forks=forks,exceptional_holes=holes,augmentable=True),indent=2))
