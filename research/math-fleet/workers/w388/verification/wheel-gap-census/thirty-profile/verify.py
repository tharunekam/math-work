"""Rebuild the exact 30-point obstruction using ordinary lists and residue sets."""
import json
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
small = [3, 5, 7, 11, 13, 17]
wheel = [p for p in range(2, 61) if all(p % q for q in range(2, int(p ** .5) + 1))]
k, width = 30, 136

# A surviving normalized 30-set includes zero. An omitted residue cannot be zero.
# At two the only available class is one, leaving these 69 even positions.
frontier = [tuple(range(0, width + 1, 2))]
trace = []
for p in small:
    next_frontier = []
    for sites in frontier:
        for omitted in range(1, p):
            rest = tuple(n for n in sites if n % p != omitted)
            if len(rest) >= k:
                next_frontier.append(rest)
    frontier = next_frontier
    trace.append(len(frontier))
assert trace == [2, 8, 48, 133, 14, 2]
a, b = frontier
assert len(a) == len(b) == k and a[-1] == b[-1] == width
assert tuple(width - t for t in a[::-1]) == b
check_admissible = lambda pattern: all(len({a % p for a in pattern}) < p for p in wheel if p <= len(pattern))
assert all(check_admissible(t) for t in frontier)
cross = {(i, j): max(x+y for x, y in zip(left, right[::-1]))
         for i, left in enumerate(frontier) for j, right in enumerate(frontier)}
assert cross == {(0, 0): 142, (0, 1): 136, (1, 0): 136, (1, 1): 142}

# The displacement from one copy to the other is s=d+136. Compute its admissible
# classes twice, by translating whole realized patterns and by missed classes.
rules = {}
for p in wheel:
    good = {s for s in range(p) if
            len({x % p for x in a} | {(s+x) % p for x in a}) < p}
    for pattern in frontier:
        missing = set(range(p)) - {x % p for x in pattern}
        assert good == {(v-u) % p for u in missing for v in missing}
    if p <= 23:
        assert good == {0}
    elif p == 31:
        assert set(range(p)) - good == {6, 7, 24, 25}
    elif p == 37:
        assert set(range(p)) - good == {6, 31}
    else:
        assert len(good) == p
    rules[p] = sorted(good)
P = prod(p for p in wheel if p <= 23)
assert P == 223092870
first = next(s for s in range(P, 8*P, P) if all(s % p in allowed for p, allowed in rules.items()))
assert first == 446185740
facts = {"k": k, "diameter": width, "phase_wheel": str(prod(wheel)), "even_phases": str(prod(wheel)//2),
         "equality_phases": str(prod(map(len, rules.values()))),
         "first_positive_equality_separation": first-width, "full_lists": [list(a), list(b)],
         "live_frontiers": trace, "same_orientation_max": cross[(0,0)], "required_divisor": P,
         "extra_forbidden_residues": {"31": [6, 7, 24, 25], "37": [6, 31]}}
reference = json.loads((HERE / "certificate.json").read_text())
assert facts == reference
print(json.dumps(facts, sort_keys=True))
