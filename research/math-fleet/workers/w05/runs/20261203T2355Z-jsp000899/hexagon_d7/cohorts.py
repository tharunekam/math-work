"""Check all four-member generic cohorts against the seven lengths fixed by one anchor."""
from itertools import combinations,permutations
from collections import Counter
import json
from anchors import A,dist,radkey,run as anchors


def run():
    _,orbits=anchors();rows=[];survivors=[]
    for o,C in orbits.items():
        pool=set(A)|set(C);keys={radkey(x) for x in pool};assert len(pool)==len(keys)==7
        compatible=[p for oo,D in orbits.items() if {radkey(x) for x in D}<=keys for p in oo]
        assert len(set(compatible))==len(compatible)
        n=len(compatible);edges={(i,j) for i,j in combinations(range(n),2) if radkey(dist(compatible[i],compatible[j])) in keys}
        def clique(I):return all(edge in edges for edge in combinations(I,2))
        cs={k:sum(clique(I) for I in combinations(range(n),k)) for k in (2,3,4)}
        axial=[(v,w,z) for v,w,z in permutations(pool,3) if not radkey(v+z-2*w) and not radkey((v-w)**2-3*(w-1))]
        row={'axial_triples':[[str(x) for x in tri] for tri in axial],'anchor':list(map(str,sorted(o,key=str)[0])),'compatible_generic_sites':n,'two_cliques':cs[2],'three_cliques':cs[3],'four_cliques':cs[4]};rows.append(row)
        if cs[2] or axial:survivors.append(row)
    return {'palettes':rows,'unresolved':survivors}


if __name__=='__main__': print(json.dumps(run(),indent=2))
