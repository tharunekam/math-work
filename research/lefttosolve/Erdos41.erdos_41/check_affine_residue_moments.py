"""Exact finite integration of signed modular collision counts over [3,4]×[0,1]."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import ceil, floor
import json


def cells(row):
    # Each intercept boundary is an affine segment ending where two boundary
    # lines cross or where it meets intercept 0 or 1.
    slopes = {Fraction(3), Fraction(4)}
    for a, b in combinations(sorted({0, *row}), 2):
        d = b-a
        slopes.update(Fraction(k, d) for k in range(3*d+1, 4*d))
    grid = sorted(slopes)
    for left, right in zip(grid, grid[1:]):
        slope = (left+right)/2
        offsets = sorted({Fraction(0), Fraction(1), *(ceil(slope*a)-slope*a for a in row)})
        for lo, hi in zip(offsets, offsets[1:]):
            middle = (lo+hi)/2
            sites = tuple(floor(slope*a+middle) for a in row)
            # The height of this cell is affine throughout the slope interval.
            yield sites, (right-left)*(hi-lo)


def three_unique(row):
    vals = [sum(t) for t in combinations_with_replacement(row, 3)]
    return len(vals) == len(set(vals))


def sum_weights(row, signs, weights):
    result = defaultdict(int)
    for inds in product(range(len(row)), repeat=len(signs)):
        label = 0
        value = 1
        for j, i in enumerate(inds):
            label += signs[j]*row[i]
            value *= weights[j][i]
        result[label] += value
    return result


def replay(row):
    assert three_unique(row)
    masses = defaultdict(Fraction)
    cell_count = 0
    for sites, area in cells(row):
        masses[sites] += area
        cell_count += 1
    assert sum(masses.values()) == 1 and all(p > 0 for p in masses.values())
    assert all(three_unique(sites) for sites in masses)
    n = len(row)
    one = (1,)*n
    alternating = tuple((-1)**i*(1+i%2) for i in range(n))
    roles = (((1,), (one,)), ((1,-1), (one,alternating)),
             ((1,1,-1), (alternating,one,one)), ((1,1,1), (one,one,one)))
    fractions = {}
    for signs, weights in roles:
        possible = [(p, sum_weights(sites, signs, weights)) for sites,p in masses.items()]
        energy = 1
        for role in weights:
            energy *= sum(v*v for v in role)
        top = Fraction(0)
        for q in [2,3,4,5,7,8,11,16,23,32,41,64,127,256,1024]:
            average = Fraction(0)
            for area, counts in possible:
                r = defaultdict(int)
                for label, weight in counts.items():
                    r[label % q] += weight
                total = sum(r.values())
                square = sum(v*v for v in r.values())-Fraction(total*total,q)
                assert square >= 0
                if q >= 1024:
                    assert sum(v*v for v in r.values()) == sum(v*v for v in counts.values())
                average += area*square
            top = max(top,average/energy)
        fractions[str(signs)] = str(top)
    return dict(sites=row,parameterCells=cell_count,distinctImages=len(masses),
                exactTests=len(roles)*15,largestObservedNormalizedVariances=fractions)


if __name__ == '__main__':
    print(json.dumps([replay((0,1,4,13)),replay((1,2,5,14,41))], indent=2))
