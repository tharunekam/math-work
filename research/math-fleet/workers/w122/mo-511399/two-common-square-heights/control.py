"""Independent small control using coefficient iteration and direct exact roots."""
from collections import defaultdict
from itertools import combinations
import json
from math import gcd, isqrt, prod

from paired import pair
from search import scan


def square(n):
    return isqrt(n) ** 2 == n


expected = defaultdict(set)
actual = defaultdict(set)
choices = checks = extras = 0
for u, v in combinations(range(1, 13), 2):
    neighbors = [a for a in range(1, 7501) if square(1 + a*u) and square(1 + a*v)]
    assert pair((u, v, 7500)) == [u, v, neighbors]
    row = scan((u, v, neighbors, 512))
    for a, b, c in combinations(neighbors, 3):
        g = gcd(a, b, c)
        key = (a//g, b//g, c//g)
        marks = {x for x in range(1, 513) if square(prod(1 + x*k for k in key))}
        known = {u*g, v*g}
        expected[key].update(known | marks)
        actual[key].update(known)
        choices += 1
        extras += len(marks-known)
        checks += 512
    for key, pairs in row['more']:
        for x, y in pairs:
            assert prod(1 + k*x for k in key) == y*y
            actual[tuple(key)].add(x)
assert actual == expected
print(json.dumps({'height_pairs': 66, 'coefficient_cap': 7500, 'triple_occurrences': choices,
                  'primitive_models': len(actual), 'direct_positive_input_checks': checks,
                  'additional_mark_occurrences': extras}, sort_keys=True))
