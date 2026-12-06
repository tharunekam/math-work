"""Verify the Sidon property by sums, then certify a lower bound at every prefix."""
from bisect import bisect_right
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
import sys

certificate = json.load(sys.stdin)
blocks = certificate["coordinates"]
points = sorted(x for block in blocks for x in block)
assert all(2**j <= x < 2**(j + 1) for j, block in enumerate(blocks) for x in block)
assert len(points) == len(set(points))
sums = {a + b for a, b in combinations_with_replacement(points, 2)}
assert len(sums) == len(points) * (len(points) + 1) // 2

def minimum_prefix_ratio(lo, stop):
    # A(x) and floor(log2 x) are constant between events. The ratio decreases there.
    events = {lo, stop} | {x for x in points if lo < x < stop}
    events.update(2**j for j in range(1, stop.bit_length()) if lo < 2**j < stop)
    endpoints = [end - 1 for end in sorted(events)[1:]]
    return min((Fraction(bisect_right(points, x)**2 * (x.bit_length() - 1)**2, x), x)
               for x in endpoints)

stop = 2**(len(blocks) + 1)
ranges = {}
for lo in (2, 2**10, 2**20):
    if lo >= stop:
        continue
    value, witness = minimum_prefix_ratio(lo, stop)
    ranges[str(lo)] = {"minimum_Ax_squared_floorlog2x_squared_over_x": str(value),
                       "minimizer": witness, "upper_exclusive": stop}
print(json.dumps({
    "coordinates_sha256": sha256(json.dumps(blocks, separators=(",", ":")).encode()).hexdigest(),
    "unique_unordered_pair_sums_including_doubles": len(sums),
    "global_points": len(points), "prefix_ranges": ranges}, indent=2))
