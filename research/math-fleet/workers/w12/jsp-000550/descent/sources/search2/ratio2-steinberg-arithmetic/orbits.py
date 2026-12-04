"""Enumerate the exact S6-orbits in the 16-dimensional characteristic-2 module."""
from collections import Counter
from verify import action_table,mask_basis
import json

e,_,columns,action=action_table()
basis=mask_basis(columns)
span=[0]
for v in basis:span += [z^v for z in span]
unseen=set(span)-{0}
assert len(unseen)==65535
sizes=Counter()
while unseen:
    v=min(unseen);support=[j for j in range(45) if v>>j&1]
    orbit={sum(1<<perm[j] for j in support) for perm in action}
    assert orbit.issubset(unseen)
    unseen-=orbit;sizes[len(orbit)]+=1
print(json.dumps({'nonzero_vectors':len(span)-1,'orbits':sum(sizes.values()),'orbit_sizes':dict(sorted(sizes.items()))},sort_keys=True,indent=2))
