"""Construct and replay the fixed divisors for a concrete eight-window block."""
import json
from math import lcm

def factors_at(exponent):
    n = 2**exponent
    forms = [(odd * 2**(exponent + j) + 1) for odd, offsets in
             [(1, (0, 1, 2)), (3, (-1, 0, 1)), (5, (-2, -1, 0)), (7, (-2, -1, 0))]
             for j in offsets]
    return forms + [8*n-d for d in (3, 11, 19, 27)] + [4*n-5, 4*n-1]

def smallest_factor(value):
    d = 3
    while d*d <= value and value % d:
        d += 2
    return d if d*d <= value else value

rows = [[smallest_factor(value) for value in factors_at(a)] for a in range(15,23)]
# Fermat's little theorem also works and keeps the period construction elementary.
period = lcm(*(p-1 for row in rows for p in row))
for a,row in enumerate(rows,15):
    for value, p in zip(factors_at(a),row,strict=True):
        assert value % p == 0 and smallest_factor(p) == p and pow(2,period,p) == 1
print(json.dumps(dict(start=15,windows=8,period=str(period),divisors=rows), separators=(',', ':')))
