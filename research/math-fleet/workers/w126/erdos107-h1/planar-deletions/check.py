"""Verify integer-coordinate counterexamples for deleting each of the 16 labels."""
from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path

PINS = {(6, 7, 8): True, (7, 8, 9): False, (6, 7, 9): True,
        (6, 8, 9): True, (3, 4, 5): False, (10, 11, 12): True, (7, 9, 10): True}

def orientation(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def hull_size(points):
    def boundary(ordered):
        chain = []
        for point in ordered:
            while len(chain) >= 2 and orientation(chain[-2], chain[-1], point) <= 0:
                chain.pop()
            chain.append(point)
        return len(chain)
    return boundary(points)+boundary(reversed(points))-2

def verify(record):
    hole = record['missing_label']
    labels = [i for i in range(16) if i != hole]
    points = record['points']
    if len(points) != 15 or any(len(p) != 2 or any(type(x) is not int for x in p) for p in points):
        raise ValueError('Expected fifteen integer pairs')
    if any(p[0] >= q[0] for p,q in zip(points, points[1:])):
        raise ValueError('The abscissae must be strictly increasing')
    by_label = dict(zip(labels, points))
    signs = {}
    for t in combinations(labels, 3):
        d = orientation(*(by_label[i] for i in t))
        if d == 0:
            raise ValueError(('collinear', t))
        signs[t] = d > 0
    kept = {t:v for t,v in PINS.items() if hole not in t}
    if any(signs[t] != v for t,v in kept.items()):
        raise ValueError(('wrong fixed sign', hole))
    for four in combinations(labels, 4):
        bits = [signs[t] for t in combinations(four,3)]
        if sum(a != b for a,b in zip(bits,bits[1:])) > 1:
            raise ValueError(('invalid packet', four))
    def mono(t,bit):
        return all(signs[tri] == bit for tri in combinations(t,3))
    fives = list(combinations(labels,5))
    negative_fives = [t for t in fives if mono(t,False)]
    if not negative_fives or any(mono(t,True) for t in fives):
        raise ValueError('Expected negative five-sets and no positive five-set')
    sixes = list(combinations(labels,6))
    if any(hull_size([by_label[i] for i in t]) == 6 or mono(t,False) for t in sixes):
        raise ValueError('Unexpected convex hexagon or negative six-set')
    for a,b in combinations(labels,2):
        inside = [v for v in labels if a<v<b]
        def has_chain(size,bit):
            return any(all(signs[t] == bit for t in zip(seq,seq[1:],seq[2:]))
                       for mid in combinations(inside,size-2) for seq in [(a,*mid,b)])
        if ((has_chain(4,False) and has_chain(4,True)) or
            (has_chain(5,False) and has_chain(3,True))):
            raise ValueError(('joined configuration',a,b))
    return dict(missing_label=hole, fixed_signs_checked=len(kept), triples=len(signs),
                packets=1365, positive_five_sets=0, negative_five_sets=len(negative_fives),
                example_negative_five=negative_fives[0], six_sets_checked=len(sixes),
                convex_hexagons=0, negative_six_sets=0, joined_44=0, joined_53=0,
                coordinate_bound=max(abs(t) for point in points for t in point))

if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('witnesses',type=Path)
    families=json.loads(parser.parse_args().witnesses.read_text())
    records=sorted((dict(missing_label=label,points=family['points']) for family in families
                    for label in family['missing_labels']), key=lambda r:r['missing_label'])
    if [r['missing_label'] for r in records] != list(range(16)):
        raise ValueError('One witness for every omitted label is required')
    print(json.dumps([verify(r) for r in records],indent=2))
