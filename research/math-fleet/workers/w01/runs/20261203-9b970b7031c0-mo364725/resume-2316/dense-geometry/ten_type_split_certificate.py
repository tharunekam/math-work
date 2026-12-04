"""Exact four-minor search after cutting between two rainbow edges of a monochromatic tetrahedron in the ten-type core."""
from collections import Counter
from itertools import combinations, product
import json

TYPES = ((0,1,-2),(0,1,2),(0,2,-1),(0,2,1),
         (1,-1,-1),(1,-1,1),(1,1,-1),(1,1,1),(0,0,3),(0,3,0))
# Each tuple lists G, negative-e2 rainbow, and positive-e2 rainbow of the P2 tet.
TETS = ((1,5,6),(0,4,7))


def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - b[0]*(a[1]*c[2]-a[2]*c[1])
            + c[0]*(a[1]*b[2]-a[2]*b[1]))


def run():
    cofactors={}
    for choice in combinations(range(len(TYPES)),4):
        c=[TYPES[i] for i in choice]
        cofactors[choice]=tuple((-1)**(k+3)*det3(*(c[:k]+c[k+1:])) for k in range(4))
    options=[range(min(0,v[1]),max(0,v[1])+1) for v in TYPES]
    options[-1]=(1,2)
    counts=Counter()
    hist=[Counter(),Counter()]
    for d in product(*options):
        counts['possible_unconstrained_rows']+=1
        for n,(gain,minus,plus) in enumerate(TETS):
            if -d[minus]==d[plus] or d[gain]-d[minus]+d[plus]!=d[-1]:
                continue
            counts[f'admissible_tetrahedron_{n}']+=1
            unit_count=sum(abs(sum(d[i]*v for i,v in zip(choice,cof)))==1
                           for choice,cof in cofactors.items())
            assert unit_count>0, (n,d)
            hist[n][unit_count]+=1
    return dict(types=TYPES, actual_tetra_patterns=TETS, counts=counts,
                unit_minor_count_histograms=[dict(sorted(h.items())) for h in hist])


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
