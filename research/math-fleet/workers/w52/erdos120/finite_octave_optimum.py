"""Exact finite-grid optimum for all real slopes in [1,2] and all translations."""
from fractions import Fraction as F
from itertools import combinations
from math import floor, ceil
import json


def chambers(points, q):
    cuts = {F(1), F(2)}
    for x, y in combinations(sorted(set(points) | {F(0)}), 2):
        d = (y-x)*q
        for n in range(ceil(d), floor(2*d)+1):
            cuts.add(n/d)
    slopes = sorted(cuts)
    types = set()
    for left, right in zip(slopes, slopes[1:]):
        s = (left+right)/2
        values = [q*s*x for x in points]
        thresholds = sorted({F(0),F(1),*[(-v)%1 for v in values]})
        for lo,hi in zip(thresholds, thresholds[1:]):
            t = (lo+hi)/2
            pattern = {floor(v+t)%q for v in values}
            # Translations by any integer residue are included; anchor one point.
            origin = min(pattern)
            types.add(tuple(sorted((d-origin)%q for d in pattern)))
    return types


def optimum(points, q):
    types = chambers(points, q)
    all_bits = (1<<q)-1
    # A hitting set must contain at least ceil(q/k) cells for k sample points.
    lower = ceil(F(q,len(points)))
    for size in range(lower,q+1):
        examined = 0
        # By cyclic symmetry any nonempty optimal solution can contain cell 0.
        for extra in combinations(range(1,q),size-1):
            chosen = 1 + sum(1<<x for x in extra)
            rotations = [((chosen>>d) | (chosen<<(q-d))) & all_bits for d in range(q)]
            examined += 1
            for pattern in types:
                hit = 0
                for d in pattern:
                    hit |= rotations[d]
                if hit != all_bits:
                    break
            else:
                return {"q":q,"points":len(points),"minimum_cells":size,
                        "minimum_fraction":str(F(size,q)),"cells":[0,*extra],
                        "arrangement_patterns":len(types)}
    raise AssertionError("the full grid must hit every translate")


if __name__ == "__main__":
    rows=[]
    for size in (3,4,5):
        points=[F(1,2**(2**n)) for n in range(size)]
        for q in (7,8,9,10,11,12,13,14,15,16,17):
            rows.append(optimum(points,q))
    print(json.dumps({"pattern":"2^(-2^n) starting n=0","slope":[1,2],
                      "method":"exact arrangement and exhaustive cyclic hitting sets",
                      "results":rows},indent=2))
