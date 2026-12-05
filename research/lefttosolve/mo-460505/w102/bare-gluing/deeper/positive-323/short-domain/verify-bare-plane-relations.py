"""Replay two unconditional plane equalities of bare specimen 323 using only its rooted Steiner triples."""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


def check(test, message):
    if not test:
        raise ValueError(message)


POWERS = (1, 3, 9, 27, 81, 243, 729)


def add(x, y):
    return sum(p * ((x // p + y // p) % 3) for p in POWERS)


def sub(x, y):
    return add(x, add(y, y))


def differences(points):
    return {sub(x, y) for x in points for y in points if x != y}


def defect(points):
    x, y, z = points
    return add(x, add(y, z))


def geometry(sample):
    table = {1: 0, 2: 0}
    for triple in sample['specification']:
        points = []
        for j, i in enumerate(triple):
            horizontal = int(''.join(map(str, sample['rows'][i])), 3)
            points.append(3 * horizontal + (sample['phases'][i] + int(j == 2)) % 3)
        t = defect(points)
        for d in differences(points):
            check(table.setdefault(d, t) == t, 'inconsistent bare directions')
    check(len(table) == 218, 'expected 218 signed bare directions')
    return table


def noncollinear(seed, table):
    check(len(seed) == len(set(seed)) == 3, 'invalid generating triangle')
    check(any(d in table and table[d] != defect(seed) for d in differences(seed)),
          'noncollinearity does not follow from a prescribed pair')


def add_joins(points, joins, table):
    H = set(points)
    for x, y, z in joins:
        check(x != y and {x, y} <= H and z not in H, 'unauthorized join inputs or reused point')
        check(table.get(sub(x, y)) == defect([x, y, z]), 'join disagrees with Steiner line')
        H.add(z)
    return H


def affine_span_size(points):
    origin = points[0]
    subgroup = {0}
    for x in points[1:]:
        v = sub(x, origin)
        if v not in subgroup:
            subgroup = {add(h, shift) for h in subgroup for shift in (0, v, add(v, v))}
    return len(subgroup)


def verify(corpus, evidence):
    check(corpus['sample'] == evidence['sample'] == 323 and evidence['host_hypotheses'] == [],
          'expected the bare sample')
    table = geometry(corpus['sample_record'])
    result = []
    for fact in evidence['facts']:
        shared = fact['shared']
        t = defect(shared)
        signed = differences(shared)
        check(t == fact['possible_line_sum'] and len(signed) == 6
              and sorted(signed) == fact['required_signed_differences']
              and signed.isdisjoint(table), 'wrong hypothetical line')
        hypothetical = table | {d: t for d in signed}
        contradiction = fact['if_collinear_contradiction']
        seed = contradiction['seed']
        noncollinear(seed, hypothetical)
        x, y, witnessed_sum = contradiction['noncollinearity_witness']
        check(x != y and {x, y} <= set(seed) and hypothetical[sub(x, y)] == witnessed_sum
              and witnessed_sum != defect(seed), 'incorrect noncollinearity witness')
        H = add_joins(seed, contradiction['joins'], hypothetical)
        check(len(H) == contradiction['size'] == 28, 'expected 28 distinct coplanar points')
        fragments = []
        for piece in fact['two_plane_generators']:
            noncollinear(piece['seed'], table)
            forced = add_joins(piece['seed'], piece['joins'], table)
            check(forced == set(piece['forced_points']) and len(forced) == 6, 'unexpected source plane')
            fragments.append(forced)
        check(len(fragments) == 2 and set.intersection(*fragments) == set(shared),
              'wrong common triangle')
        U = add_joins(set.union(*fragments), fact['additional_joint_joins'], table)
        check(sorted(U) == fact['unconditionally_coplanar_points'] and len(U) == 9,
              'wrong mandatory coplanar set')
        size = affine_span_size(sorted(U))
        check(size == 729, 'expected affine rank six')
        result.append({'forbidden_sum': t, 'impossible_plane_size': len(H), 'mandatory_points': len(U),
                       'affine_span_size': size})
    check(len(result) == 2 and {f['forbidden_sum'] for f in result} == {709, 1462},
          'missing mandatory plane equality')
    return result


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, default=here/'direct-census.json')
    parser.add_argument('--evidence', type=Path, default=here/'bare-unconditional-merged-planes.json')
    args = parser.parse_args()
    raw = args.evidence.read_bytes()
    result = verify(json.loads(args.corpus.read_bytes()), json.loads(raw))
    print(json.dumps({'evidence_sha256': sha256(raw).hexdigest(), 'verified': result}, sort_keys=True))


if __name__ == '__main__':
    main()
