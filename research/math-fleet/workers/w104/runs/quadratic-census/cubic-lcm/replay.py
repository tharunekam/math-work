"""Enumerate support triples up to translation; no field-element enumeration is needed."""
from itertools import combinations
from math import lcm
import json

components = (1, 3, 5, 7, 9)
half_steps = sorted({lcm(*parts) for size in range(1, len(components) + 1)
                     for parts in combinations(components, size)})

def normalized_supports(t):
    modulus = 4 * t
    return {tuple(sorted((x - y) % modulus for x in (0, t, 2*t))) for y in (0, t, 2*t)}

rows = []
for s in half_steps:
    n = 4*s
    checks = [(4*t, normalized_supports(t)) for t in components if s % t == 0]
    surviving = set()
    for b, c in combinations(range(1, n), 2):
        if all(tuple(sorted((0, b % modulus, c % modulus))) in allowed
               for modulus, allowed in checks):
            surviving.add((0, b, c))
    assert surviving == normalized_supports(s)
    rows.append({'degree': n, 'divisor_degrees': [modulus for modulus, _ in checks],
                 'three_ones_including_zero_tested': (n-1)*(n-2)//2,
                 'surviving_anchored_supports': sorted(surviving), 'frobenius_orbits': 1})
print(json.dumps(rows, indent=2))
