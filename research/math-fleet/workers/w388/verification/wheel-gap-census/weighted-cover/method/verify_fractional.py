"""Exact integer replay of positive fractional branch-cover witnesses."""
from itertools import product
from pathlib import Path
from collections import defaultdict
import json

PRIMES = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73)
root = Path(__file__).resolve().parent
rows = json.loads((root / "fractional-branches.json").read_bytes())
expected = set(product(range(3), range(5))) | {(1,2,2), (2,4,3)}
seen = set()
for row in rows:
    fixed = tuple(row["fixed"])
    assert fixed in expected and fixed not in seen
    seen.add(fixed)
    den = int(row["den"])
    assert den > 0
    holes = [i for i in range(1, 96) if all(i % p != r for p, r in zip(PRIMES, fixed))]
    assert len(holes) == row["holes"]
    weights = {}
    budgets = defaultdict(int)
    for p, r, numerator in row["weights"]:
        weight = int(numerator)
        assert p in PRIMES[len(fixed):] and 0 <= r < p and weight > 0
        assert (p,r) not in weights
        weights[p,r] = weight
        budgets[p] += weight
    assert all(b <= den for b in budgets.values())
    for i in holes:
        assert sum(weights.get((p, i % p), 0) for p in PRIMES[len(fixed):]) >= den
assert seen == expected
print(json.dumps({"prefixes_after_3_5":15, "exceptional_prefixes_after_3_5_7":2,
                  "point_inequalities":sum(r["holes"] for r in rows),
                  "positive_masses":sum(len(r["weights"]) for r in rows)}, sort_keys=True))
