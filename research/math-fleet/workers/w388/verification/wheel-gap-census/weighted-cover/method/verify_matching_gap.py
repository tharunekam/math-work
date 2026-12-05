"""Independently replay the integral and fractional 37-sieve example."""
import json
from pathlib import Path

fixed = {2: 1, 3: 2, 5: 3, 7: 3, 29: 6, 31: 5, 37: 3}
free = (11, 13, 17, 19, 23)
primes = [p for p in range(2, 38) if all(p % d for d in range(2, p))]
assert sorted([*fixed, *free]) == primes
points = [i for i in range(43) if all(i % p != r for p, r in fixed.items())]
assert points == [0, 4, 12, 16, 22, 30, 34, 42]
all_mask = (1 << len(points)) - 1


def class_mask(q, r):
    return sum(1 << j for j, i in enumerate(points) if i % q == r)


states = {0: ()}
counts = []
for q in free:
    states = {mask | class_mask(q, r): (*prior, r)
              for mask, prior in states.items() for r in range(q)}
    counts.append(len(states))
assert all_mask not in states
optimal = max(states, key=int.bit_count)
assert optimal.bit_count() == 7
two_class_residues = {11: (0, 1), 13: (4, 3), 17: (0, 12), 19: (4, 16), 23: (22, 7)}
twice_cover = [sum(i % q in residues for q, residues in two_class_residues.items()) for i in points]
assert twice_cover == [2] * len(points)
for q, residues in two_class_residues.items():
    assert len(set(residues)) == 2 and all(0 <= r < q for r in residues)
print(json.dumps({"fixed": fixed, "free": free, "points": points, "integral_optimum": 7,
                  "optimal_residues": states[optimal], "fractionally_covered": len(points),
                  "twice_coverage": twice_cover, "distinct_covered_subsets_by_stage": counts},
                 sort_keys=True))
