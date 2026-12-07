"""Compute every line in each factor and product independently; compare spectra."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from math import gcd
import json

from test_grid_shapes import shape


def four_lines(points):
    lines = defaultdict(set)
    for p, q in combinations(points, 2):
        diff = tuple(y-x for x,y in zip(p, q))
        pivot = next(i for i,x in enumerate(diff) if x)
        signed = reduce(gcd, diff) * (1 if diff[pivot] > 0 else -1)
        v = tuple(x//signed for x in diff)
        offset = tuple(v[pivot]*x-a*p[pivot] for a,x in zip(v,p))
        lines[pivot, v, offset].update((p,q))
    assert all(len(line)<=4 for line in lines.values())
    counts = Counter()
    for (pivot, _, _), line in lines.items():
        if len(line)==4:
            counts[shape(tuple(sorted(p[pivot] for p in line)))] += 1
    return counts


def columns(slices):
    return [(x,y) for x,axis in enumerate(slices) for y in axis]


def main():
    a,b,c,d=(0,1,2,3),(0,1,2,5),(0,3,4,5),(0,1,3,4)
    clouds = [columns(s) for s in ((a,), (a,b), (c,d,b), (a,b,c,d), (a,b,c,(0,2)), (b,d,(2,),c))]
    clouds += [[(i,i*i) for i in range(7)], [(0,)], []]
    spectra = [four_lines(x) for x in clouds]
    pairs = products = mixed = 0
    for i,j in combinations_with_replacement(range(len(clouds)),2):
        p,q = clouds[i],clouds[j]
        left,right = spectra[i],spectra[j]
        cross = sum(h*amount*right[(tag,h)] for (tag,h),amount in left.items())
        expected = len(q)*sum(left.values())+len(p)*sum(right.values())+cross
        grid = [x+y for x,y in product(p,q)]
        got = sum(four_lines(grid).values())
        assert expected == got
        pairs += len(grid)*(len(grid)-1)//2
        mixed += cross
        products += 1
    print(json.dumps({'products':products,'product_pairs_examined':pairs,
                      'mixed_lines_predicted_in_all_examples':mixed,
                      'all_product_identities_passed':True}, indent=2))


if __name__=='__main__':
    main()
