"""Independent difference-count verification of the two fixed-point-free cases."""
from itertools import combinations
import json


def count_differences(a, b):
    result = [0] * 133
    for x in a:
        for y in b:
            result[(x - y) % 133] += 1
    return result


def verify(u):
    unseen = set(range(1, 133))
    cycles = []
    while unseen:
        x = min(unseen)
        orbit = [x]
        y = u*x % 133
        while y != x:
            orbit.append(y)
            y = u*y % 133
        unseen.difference_update(orbit)
        cycles.append(orbit)
    survived = []
    for a, b, c, d in combinations(cycles, 4):
        points = [0, *a, *b, *c, *d]
        counts = count_differences(points, points)
        if set(counts[1:]) <= {0, 1, 3}:
            survived.append(points)
    compatible = sum(set(count_differences(a, b)) <= {0, 1, 3} for a, b in combinations(survived, 2))
    return {'multiplier': u, 'self_compatible': len(survived), 'compatible_pairs': compatible}


if __name__ == '__main__':
    result = [verify(u) for u in (11, 30)]
    assert [(r['self_compatible'], r['compatible_pairs']) for r in result] == [(36,0),(72,0)]
    print(json.dumps(result, indent=2))
