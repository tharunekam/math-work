"""Exhaust each finite state cycle and test the two proposed observation bounds."""
from hashlib import sha256
import json
from pathlib import Path

here = Path(__file__).resolve().parent
source = here / "Rule30WesternReturnTime.lean"
if not source.exists():
    source = here.parent / "w51-rule30-20261205t0202z/lean" / source.name

max_depth = 512
max_spacing = 64
mask = (1 << (max_depth + 1)) - 1
rows = []
seen = {}
row = 1
while row not in seen:
    seen[row] = len(rows)
    rows.append(row)
    row = ((row << 2) ^ ((row << 1) | row)) & mask
start = seen[row]
period = len(rows) - start

def state(t):
    return rows[t] if t < start else rows[start + (t - start) % period]

def bit(t, j):
    return (state(t) >> j) & 1

def prefix(d, p, depth):
    return all(bit(d + r, r) == bit(d + r + p, r) for r in range(depth + 1))

# For each p, exhaustive enumeration of the entire finite prefix and cycle
# determines the existence of a p-return, including returns during the transient.
true_widths = false_widths = 0
for p in range(1, max_spacing + 1):
    deltas = [row ^ state(t + p) for t, row in enumerate(rows)]
    first = max((value & -value).bit_length() - 1 if value else max_depth + 1 for value in deltas)
    for depth in range(max_depth + 1):
        expected = depth < first
        t = depth * p
        observed = not ((state(t) ^ state(t + p)) & ((1 << (depth + 1)) - 1))
        assert observed == expected
        assert prefix(depth * (p - 1), p, depth) == expected
        true_widths += expected
        false_widths += not expected

# Simulate the physical line in signed coordinates using a set of black
# cells, without packing rows or using the finite window transition.
physical = [{0}]
for t in range(150):
    prev = physical[-1]
    physical.append({
        x for x in range(-t - 1, t + 2)
        if ((x - 1 in prev) != ((x in prev) or (x + 1 in prev)))
    })
checks = 0
for d in range(65):
    for p in range(1, 17):
        for r in range(33):
            assert (-d in physical[d + r]) == bool(bit(d + r, r))
            assert (-(d + p) in physical[d + p + r]) == bool(bit(d + p + r, r))
            checks += 2

print(json.dumps({
    "source_sha256": sha256(source.read_bytes()).hexdigest(),
    "depths": [0, max_depth],
    "positive_spacings": [1, max_spacing],
    "largest_complete_window": {"size": max_depth + 1, "transient": start, "period": period},
    "bounded_tests_per_kind": true_widths + false_widths,
    "return_exists": true_widths,
    "return_impossible": false_widths,
    "direct_signed_cell_checks": checks,
}, indent=2))
