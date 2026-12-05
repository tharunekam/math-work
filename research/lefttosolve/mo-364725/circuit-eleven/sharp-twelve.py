"""A rank-twelve physical boundary with no integral basis of actual columns."""
from itertools import combinations, permutations
from math import gcd
from functools import reduce
import json


def members(x):
    return [i for i in range(x.bit_length()) if (x >> i) & 1]


def mask(xs):
    return sum(1 << x for x in xs)


def move(x, mapping):
    return mask(mapping[i] for i in members(x))


def entry(row, col):
    diff = row ^ col
    if row & col != row or diff.bit_count() != 1:
        return 0
    return (-1) ** ((row & (diff-1)).bit_count())


def det(a):
    b = [row[:] for row in a]
    prev = 1
    sign = 1
    for i in range(len(b)-1):
        pivot = next((j for j in range(i,len(b)) if b[j][i]),None)
        if pivot is None:
            return 0
        if pivot != i:
            b[i],b[pivot] = b[pivot],b[i]
            sign *= -1
        v=b[i][i]
        for j in range(i+1,len(b)):
            for k in range(i+1,len(b)):
                b[j][k],r=divmod(v*b[j][k]-b[j][i]*b[i][k],prev)
                assert r==0
        prev=v
    return sign*b[-1][-1]


def intersections(first,second):
    for size in range(min(len(first),len(second))+1):
        for a in combinations(first,size):
            for b in permutations(second,size):
                yield dict(zip(a,b))


def search():
    bcols=[mask(((i+0)%5,(i+1)%5,(i+2)%5)) for i in range(5)]
    brows=[bcols[i] & bcols[(i+1)%5] for i in range(5)]
    tcols=[116,53,57,86,90,105,106,108]
    trows=[41,49,52,74,82,84,100,104]
    rb=brows[0]
    best={}
    for rt in trows:
        for top in intersections(members(rb),members(rt)):
            for bot in intersections(members(31^rb),members(127^rt)):
                phi=top|bot
                phi.update(zip([i for i in range(5) if i not in phi],range(7,12)))
                seam=rt|move(rb,phi)
                bc=seam^move(rb,phi)
                tc=seam^rt
                rr1=[move(r,phi)|bc for r in brows]
                rr2=[r|tc for r in trows]
                cc1=[move(c,phi)|bc for c in bcols]
                cc2=[c|tc for c in tcols]
                if set(rr1)&set(rr2)!={seam} or set(cc1)&set(cc2):
                    continue
                if any(r&c==r for r in rr1 if r!=seam for c in cc2):
                    continue
                if any(r&c==r for r in rr2 if r!=seam for c in cc1):
                    continue
                rows=sorted(set(rr1+rr2))
                cols=cc1+cc2
                ground=reduce(int.__or__,cols)
                width=ground.bit_count()
                grade=rows[0].bit_count()
                if (width,grade) in best:continue
                mat=[[entry(r,c) for c in cols] for r in rows]
                minors=[det([row[:j]+row[j+1:] for row in mat]) for j in range(13)]
                rel=[(-1)**j*x for j,x in enumerate(minors)]
                assert all(sum(x*y for x,y in zip(row,rel))==0 for row in mat)
                assert reduce(gcd,minors)==1 and min(map(abs,minors))>1
                assert {abs(x) for x in minors[:5]}=={3} and all(abs(x) in {2,4} for x in minors[5:])
                best[width,grade]={"ground":members(ground),"lower_cardinality":grade,
                                  "rows":rows,"columns":cols,"seam":seam,"matrix":mat,
                                  "signed_maximal_minors":minors,"primitive_relation":rel}
    result={"width_grade_pairs":sorted([list(k) for k in best]),"smallest_witness":best[min(best)]}
    print(json.dumps(result,separators=(',',':')))


if __name__=="__main__":
    search()
