"""Replay the ten successor factorizations and the exact Lean dyadic definition."""
import json
from math import gcd, prod
from pathlib import Path

data = json.loads(Path(__file__).with_name("native-retry.json").read_text())
rows = data["successor_rows"]
core = {row["p"] for row in rows}
assert core == {3, 5, 7, 13, 127, 3301, 163, 1303, 3361, 8191}
for row in rows:
    n = row["p"] + 1
    factors = row["factors"]
    assert all(q in core | {2, 41} for q in factors)
    assert prod(factors) == n
    v2 = gcd(n, 2 ** (n.bit_length() - 1)).bit_length() - 1
    assert row["v2"] == factors.count(2) == v2
assert min(a for a in range(3642, 3647) if a % 4 == 2 and a % 3) == 3646
print("10 exact rows and the 3646 residue refinement pass")
