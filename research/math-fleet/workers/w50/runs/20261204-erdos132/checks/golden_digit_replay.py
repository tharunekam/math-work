"""Independently replay the first nonzero golden-coordinate digit against its squared norm."""
from collections import Counter
from itertools import product
import json

def sq(a, b):
    return (a*a + b*b, 2*a*b + b*b)

def ord2(a):
    return (abs(a) & -abs(a)).bit_length() - 1

def first_digit(values):
    level = min(ord2(x) for x in values if x)
    a, b, c, d = (x // (2**level) for x in values)
    digit = ((a+c) % 2, (b+d) % 2)
    if digit != (0, 0):
        return 2*level, digit
    return 2*level+1, (c % 2, d % 2)

width = 10
counts = Counter()
classes = {}
for a, b, c, d in product(range(-width, width+1), repeat=4):
    if (a, b, c, d) == (0, 0, 0, 0):
        continue
    x, y = sq(a, b)
    z, w = sq(c, d)
    score = (x+z, y+w)
    order, digit = first_digit((a, b, c, d))
    actual = min(ord2(v) for v in score if v)
    residue = tuple((v // (2**actual)) % 2 for v in score)
    assert actual == order
    assert residue == tuple(v % 2 for v in sq(*digit))
    expected = classes.setdefault(score, (order, digit))
    assert expected == (order, digit)
    counts[order] += 1
print(json.dumps(dict(integer_coefficient_range=[-width, width], nonzero_displacements=sum(counts.values()),
                      distinct_squared_norms=len(classes), by_order=dict(sorted(counts.items())),
                      conclusion="all norm classes determine one nonzero leading digit"), sort_keys=True))
