"""Exact decimal difference-word automaton, with a rational growth certificate."""
from collections import Counter, deque
from fractions import Fraction
from math import log10

DIGITS = range(10)
FULL = (1 << 10) - 1
def next_mask(mask, difference):
    return ((mask << difference) | (mask >> difference)) & FULL

queue = deque([FULL])
states = [FULL]
while queue:
    state = queue.popleft()
    for digit in DIGITS:
        new = next_mask(state, digit)
        if new and new not in states:
            states.append(new)
            queue.append(new)
assert all(mask == int(f"{mask:010b}"[::-1], 2) for mask in states)
edges = {s:Counter(next_mask(s, d) for d in DIGITS if next_mask(s,d)) for s in states}
def advance(v):
    return {s:sum(count * v[t] for t,count in row.items()) for s,row in edges.items()}

v = dict.fromkeys(states, 1)
for k in range(1, 45):
    u = advance(v)
    if k<=6:
        print(f"W({k})={u[FULL]}")
    v = u
u = advance(v)
lo = min(Fraction(u[s],v[s]) for s in states)
hi = max(Fraction(u[s],v[s]) for s in states)
print(f"States={len(states)}")
print(f"Rational lower bound: {lo} ({float(lo):.12f})")
print(f"Rational upper bound: {hi} ({float(hi):.12f})")
print(f"Upper exponent for output indices: {log10(float(hi)):.12f}")
rho = Fraction(8952455, 1000000)
assert all(rho * v[state] >= u[state] for state in states)
print("Verified rational certificate:", rho)
print("Growth bound constant for initial state:", Fraction(v[FULL],min(v.values())))
# Brute force direct physical paths for the first four word lengths.
from itertools import product
counts = dict.fromkeys(states,1)
for k in range(1,5):
    physical={tuple(abs(a-b) for a,b in zip(xs,xs[1:])) for xs in product(DIGITS,repeat=k+1)}
    counts = advance(counts)
    assert len(physical) == counts[FULL]
