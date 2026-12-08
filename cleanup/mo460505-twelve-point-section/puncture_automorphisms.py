"""Enumerate the induced color permutations of the 98 punctured factorization representatives."""
import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

BLOB = "5ba78e042242b3eb37dd882834e214172cfd4561"


def color_group(factors, holes):
    vertices = sorted(set(range(14)).difference(holes))
    color = [[None]*12 for _ in vertices]
    present = [set() for _ in vertices]
    special = None
    for c, factor in enumerate(factors):
        for x,y in factor:
            if {x,y} == set(holes):
                special = c
            elif x in vertices and y in vertices:
                i,j = vertices.index(x), vertices.index(y)
                color[i][j] = color[j][i] = c
                present[i].add(c)
                present[j].add(c)
    assert special is not None
    assert all(len(s)==11 for s in present)
    assert all(color[i][j] is not None for i,j in itertools.combinations(range(12),2))

    # A partial vertex map induces colors as soon as both endpoints are mapped.
    # Once a color is induced, incidence with that color must agree at every
    # vertex already mapped. The special six-edge color is intrinsic.
    permutations = []
    def extend(image, colors):
        used=set(image)
        i=len(image)
        if i==12:
            permutation=tuple(colors[c] for c in range(13))
            assert len(set(permutation)) == 13
            assert all(color[image[a]][image[b]] == permutation[color[a][b]]
                       for a,b in itertools.combinations(range(12),2))
            permutations.append(permutation)
            return
        for j in range(12):
            if j in used: continue
            updated=colors.copy()
            for old, mapped in enumerate(image):
                a,b = color[old][i],color[mapped][j]
                if a in updated and updated[a]!=b:
                    break
                updated[a]=b
            else:
                if len(set(updated.values()))!=len(updated): continue
                atlas=(*image,j)
                if all((c in present[a]) == (d in present[t])
                       for a,t in enumerate(atlas) for c,d in updated.items()):
                    extend(atlas,updated)
    extend((),{special:special})
    assert len(set(permutations))==len(permutations)
    assert all(p[special]==special for p in permutations)
    return permutations


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path)
    args=p.parse_args()
    raw=args.catalogue.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==BLOB
    table=json.loads(raw)
    holes=[(0,13),*((0,j) for j in range(1,7))]
    hist=Counter()
    exceptional=[]
    for entry in table:
        factors=entry["factors"]
        for i,factor in enumerate(factors):
            shift=lambda x: 13 if x==13 else (x+1)%13
            assert {tuple(sorted((shift(a),shift(b)))) for a,b in factor} == {
                tuple(sorted(e)) for e in factors[(i+1)%13]}
        for pair in holes:
            group=color_group(factors,pair)
            hist[len(group)]+=1
            identity=tuple(range(13))
            involutions=[p for p in group if p!=identity and all(p[p[i]]==i for i in range(13))]
            assert all(sum(x==i for i,x in enumerate(p))==1 for p in involutions)
            for p in group:
                assert all(tuple(p[q[i]] for i in range(13)) in group for q in group)
            if len(group)>1:
                exceptional.append((entry["starters"][0],pair,len(group),len(involutions)))
    assert len(table)==14 and hist=={1:88,2:6,3:3,12:1}
    for row in exceptional:
        starter,pair,size,involutions=row
        print(starter,*pair,size,involutions)
    print("group orders and counts",sorted(hist.items()))
    print("every induced involution fixes exactly one color")


if __name__=="__main__":
    main()
