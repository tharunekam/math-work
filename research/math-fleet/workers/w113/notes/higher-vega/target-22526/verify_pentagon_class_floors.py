"""Independently replay the full five-class capacity optimization certificates."""
import json
from fractions import Fraction
from pathlib import Path
from collections import Counter

from verify_strict_joins import adjacent

HERE = Path(__file__).resolve().parent
SITES = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14)
SITE_BITS = range(len(SITES))
ADJ = [sum((1 << j) for j in SITE_BITS if adjacent(a,SITES[j])) for a in SITES]

def maximal_blowups():
    valid = []
    for mask in range(1 << len(SITES)):
        neighborhoods = {ADJ[i] & mask for i in SITE_BITS if (mask >> i) & 1}
        if len(neighborhoods) != 5:
            continue
        classes = [sum(1 << i for i in SITE_BITS if (mask >> i) & 1 and ADJ[i] & mask == row)
                   for row in neighborhoods]
        if all(sum(bool(row & group) for group in classes) == 2 for row in neighborhoods):
            valid.append(mask)
    return {mask for mask in valid if not any(mask != other and mask & other == mask for other in valid)}

def verify(certificate, source):
    flag, mask = certificate['flag'], certificate['mask']
    classes = certificate['cyclic_classes']
    assert source['flag'] == flag and tuple(source['sites']) == SITES and source['owner'] == 668
    assert len(classes) == 5 and all(0 < g < 4096 for g in classes)
    assert sum(classes) == mask
    for a, left in enumerate(classes):
        for b, right in enumerate(classes):
            assert a == b or not (left & right)
            required = (a - b) % 5 in (1, 4)
            assert all(bool(ADJ[i] & (1 << j)) == required
                       for i in SITE_BITS if (left >> i) & 1 for j in SITE_BITS if (right >> j) & 1)
    rays = source['extremeRays']
    probability = [Fraction(z) for z in certificate['dual_class_weights']]
    primal = [(i,Fraction(z)) for i,z in certificate['primal_original_rays']]
    bound = Fraction(certificate['best_class_floor'])
    assert len(probability) == 5 and min(probability) >= 0 and sum(probability) == 1
    assert all(0 <= i < len(rays) and z > 0 for i,z in primal) and sum(z for i,z in primal) == 1
    mass = lambda v,g: Fraction(sum(v[i] for i in SITE_BITS if g >> i & 1), sum(v))
    assert min(sum(z*mass(rays[i],g) for i,z in primal) for g in classes) == bound
    assert max(sum(z*mass(v,g) for z,g in zip(probability,classes)) for v in rays) == bound
    return len(rays)

def main():
    data = json.loads((HERE/'pentagon-census-envelope.json').read_text())
    maximal = maximal_blowups()
    assert len(maximal) == 21
    output = []
    for flag in (2,34):
        source = json.loads((HERE/f'sharp-joins-{flag}.json').read_text())
        rows = [r for r in data if r['flag'] == flag]
        assert len(rows) == len(maximal) and {r['mask'] for r in rows} == maximal
        comparisons = sum(verify(r,source) for r in rows)
        floors = Counter(Fraction(r['best_class_floor']) for r in rows)
        active = sorted(r['mask'] for r in rows if Fraction(r['best_class_floor']) >= Fraction(19,115))
        assert all(x == Fraction(1,5) or x <= Fraction(2,15) for x in floors)
        output.append({'flag':flag,'maximal_blowups':len(maximal),'original_ray_dual_comparisons':comparisons,
                       'eligible_local_masks':active,'floor_counts':{str(k):floors[k] for k in sorted(floors)}})
    print(json.dumps(output,indent=2))
if __name__ == '__main__':
    main()
