"""Verify the exact completion bound at the 104 specified physical secants."""
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

def six_cliques(blocks):
    n=66
    allpts=(1<<n)-1
    neighbors=[allpts^(1<<i) for i in range(n)]
    for b in blocks:
        mask=sum(1<<x for x in b)
        for x in b:
            neighbors[x]&=~mask
    def grow(points,remaining):
        if len(points)==6:
            yield points
            return
        while remaining.bit_count()>=6-len(points):
            low=remaining&-remaining
            remaining-=low
            x=low.bit_length()-1
            yield from grow(points+[x],remaining&neighbors[x])
    yield from grow([],allpts)

def check(source):
    data=json.loads(source.read_text())
    existing=[tuple(x-1 for x in row) for row in data['direction_blocks']]
    fixed=[r for r in existing if any(sum(x//13==g for x in r)==3 for g in range(4))]
    residual=list(six_cliques(fixed))
    inside=[r for r in residual if 65 not in r]
    assert len(existing)==119 and len(fixed)==104
    assert len({p for r in existing for p in combinations(r,2)})==119*15
    assert len(residual)==143 and len(inside)==13 and all(min(r)>=52 for r in inside)
    # Any two new blocks may intersect in at most one direction. Three six-sets
    # in a thirteen-set have a union of size at least 18-3=15 if all three
    # pairwise intersections have size at most one, a contradiction.
    assert all(any(len(set(a)&set(b))>1 for a,b in combinations(trip,2)) for trip in combinations(inside,3))
    # At direction 66 the other five positions in distinct blocks are disjoint.
    # This gives floor(65/5)=13. The supplied witness attains the sum 104+13+2.
    return {'witness_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'fixed_physical_secants':len(fixed),'residual_six_cliques':len(residual),'through_direction_66':len(residual)-len(inside),'disjoint_from_direction_66':len(inside),'upper_bound_through_66':65//5,'upper_bound_elsewhere':2,'maximum_direction_blocks':len(fixed)+65//5+2,'witness_direction_blocks':len(existing)}
if __name__=='__main__':
    print(json.dumps(check(Path(sys.argv[1])),indent=2))
