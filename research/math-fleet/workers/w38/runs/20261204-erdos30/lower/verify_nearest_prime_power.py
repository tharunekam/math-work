"""Exact q=7 Bose--Chowla window and integer comparison of the lower bounds."""
from itertools import combinations
import json
from math import isqrt

# Work in F_7[i] with i^2=-1. The nonzero elements form a group of order 48.
def mul(x, y):
    return ((x[0]*y[0]-x[1]*y[1]) % 7, (x[0]*y[1]+x[1]*y[0]) % 7)


def logarithms(g):
    x = (1, 0)
    table = {}
    while x not in table:
        table[x] = len(table)
        x = mul(x, g)
    return table


generator = next((a, b) for a in range(7) for b in range(7)
                 if (a or b) and len(logarithms((a, b))) == 48)
logs = logarithms(generator)
marks = sorted(logs[a, 1] for a in range(7))
diff = {(b-a) % 48 for a in marks for b in marks if a != b}
assert len(diff) == 7*6 and 0 not in diff

length = 42
windows = [[i for i in range(1, length+1) if (t+i) % 48 in marks] for t in range(48)]
assert sum(map(len, windows)) == 7*length
chosen_at = max(range(48), key=lambda t: len(windows[t]))
chosen = windows[chosen_at]
assert len(chosen) == 7
assert len({b-a for a, b in combinations(chosen, 2)}) == 21

# For each pair of neighboring prime powers test the full two-sided envelope.
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def powers(limit):
    result = set()
    for p in range(2, limit+1):
        if prime(p):
            q = p
            while q <= limit:
                result.add(q)
                q *= p
    return sorted(result)


def lower(q, n):
    if q*q <= n:
        return q+1
    return (q*n + q*q-2) // (q*q-1)


values = powers(2048)
for a, b in zip(values, values[1:]):
    n = (a+1)*b - 1
    assert a*a <= n < b*b and b <= 2*a
    assert max(lower(q, n) for q in values) == a+1
print(json.dumps(dict(field="F_7[i], i^2=-1", generator=generator, modulus=48,
    modular_marks=marks, interval_length=length, translated_arc_start=chosen_at,
    actual_marks=chosen, checked_distinct_differences=21, square_below=25,
    certificate_from_previous_prime_power=6, certified_by_upper_prime_power=7,
    consecutive_prime_power_envelopes_tested=len(values)-1), indent=2))
