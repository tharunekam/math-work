"""Greedy relabelings sufficient to reject every nonminimal admissible mask."""
from six_vertex import DATA, EDGE, PERMS, PUBLISHED, TRIPLES, orbit
import json


def find_cover():
    copies = [orbit(rep) for rep in PUBLISHED]
    least = {min(c) for c in copies}
    masks = sorted(set.union(*copies) - least)
    moves = []
    for p in PERMS:
        dest = [EDGE[tuple(sorted(p[i] for i in t))] for t in TRIPLES]
        # Two ten-bit lookup tables implement the same vertex-induced permutation.
        low,high = [0],[0]
        for j in range(10):
            low += [x | dest[j] for x in low]
            high += [x | dest[10+j] for x in high]
        moves.append({k for k,m in enumerate(masks) if (low[m&1023] | high[m>>10]) < m})
    remaining=set(range(len(masks)))
    chosen=[]
    while remaining:
        n=max(range(len(moves)),key=lambda j:len(moves[j] & remaining))
        fresh=moves[n] & remaining
        assert fresh
        chosen.append(dict(permutation=PERMS[n],fresh=len(fresh)))
        remaining.difference_update(fresh)
    return dict(minima=sorted(least),cover=chosen)

if __name__=='__main__':
    print(json.dumps(find_cover(),indent=2))
