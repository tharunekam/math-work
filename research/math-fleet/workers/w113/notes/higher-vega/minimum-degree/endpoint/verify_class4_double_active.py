"""Check the incidence and category table for the double-active nine-type family."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json


def rank(rows):
    a = [list(map(F,row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r,len(a)) if a[i][j]),None)
        if pivot is None:
            continue
        a[pivot],a[r]=a[r],a[pivot]
        z=a[r][j]
        a[r]=[v/z for v in a[r]]
        for i in range(len(a)):
            if i!=r:
                z=a[i][j]
                a[i]=[x-z*y for x,y in zip(a[i],a[r])]
        r+=1
    return r


def main():
    root=Path(__file__).resolve().parent
    required=json.loads((root/'class4-forced-six.json').read_text())['required_types']
    P=[30,1696]
    Q=[172,1554]
    S=2369
    square=[225,1793,2124,2322]
    assert set(required)==set(P+Q+square+[S])
    affine={b:(0,1,0) for b in P}
    affine.update({b:(F(1,2),-1,F(1,2)) for b in Q})
    affine.update({b:(F(1,2),0,-F(1,2)) for b in square})
    affine[S]=(0,0,1)
    A=[[c>>i & 1 for c in required] for i in range(12)]
    assert rank(A)==7 and rank(A+[[int(c==P[0]) for c in required],
                               [int(c==S) for c in required]])==9
    for row in A:
        assert [sum(z*affine[c][j] for z,c in zip(row,required)) for j in range(3)]==[1,0,0]
    assert all(p&q for p in P for q in Q)
    assert all(b&S for b in square)
    assert not (P[0]&P[1]) and not (Q[0]&Q[1])
    signs={}
    for b in square:
        i,=[i for i in range(2) if P[i]&b]
        j,=[j for j in range(2) if Q[j]&b]
        signs[b]=(i,j)
    assert len(set(signs.values()))==4
    for a,b in combinations(square,2):
        sa,sb=signs[a],signs[b]
        assert (not (a&b))==(sa[0]!=sb[0] and sa[1]!=sb[1])
    cut=F(451,500)
    def bound(c):
        c=F(c)
        return (10-7*c-c*c)/16
    assert bound(cut)<F(9,50) and bound(1)==F(1,8)
    assert (10-16*F(9,50))==F(178,25) and 49+4*F(178,25)==F(1937,25)
    print(json.dumps({'scaled_total_mass':3,'scaled_minimum_degree':1,'coordinate_rank':rank(A),
        'disjoint_pairs':[P,Q],'central_type':S,'corner_zero_cost_orientation':signs,
        'central_scaled_threshold':str(cut),'physical_threshold':str(cut/3),
        'upper_at_threshold':str(bound(cut)/9),'upper_at_limiting_mass':str(bound(1)/9)},
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
