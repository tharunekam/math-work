"""Independent determinant and monotone-chain hull check on eight small lattice points."""
from itertools import combinations
from math import comb
from collections import Counter
import json

pts=[(0,0),(3,14),(5,3),(6,4),(7,1),(8,7),(12,2),(15,2)]
expected=0xb85ca0bd4ff94c
def det(a,b,c):
    ax,ay=pts[a];bx,by=pts[b];cx,cy=pts[c]
    return (bx-ax)*(cy-ay)-(by-ay)*(cx-ax)
def hull(indices):
    result=[]
    for chain in (indices,indices[::-1]):
        part=[]
        for i in chain:
            while len(part)>=2 and det(part[-2],part[-1],i)<=0: part.pop()
            part.append(i)
        result.extend(part[:-1])
    return result

signs={t:det(*t) for t in combinations(range(8),3)}
assert min(map(abs,signs.values()))>=1
bits=sum(1<<(comb(c,3)+comb(b,2)+a) for (a,b,c),d in signs.items() if d>0)
assert bits==expected
allhulls={f:hull(f) for f in combinations(range(8),5)}
maximal={k:v for k,v in allhulls.items() if len(v)==5}
assert list(maximal)==[(0,1,2,3,5)]
print(json.dumps({'ordered_lattice_points':pts,'mask':hex(bits),
                  'minimum_absolute_determinant':min(map(abs,signs.values())),
                  'hull_size_distribution':dict(sorted(Counter(map(len,allhulls.values())).items())),
                  'unique_pentagon_vertices_in_ccw_order':list(maximal.values())[0]},indent=2))
