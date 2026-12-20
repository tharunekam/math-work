"""Independently compare the two exact matching formulas with the full small-graph census."""
from math import comb, factorial
from pathlib import Path
import json


def injection_count(r, h):
    return sum((-1) ** j * comb(h, j) * factorial(r + h - j) // factorial(r)
               for j in range(h + 1))


def verify(k, r, t):
    n = r + k - t
    alternating = sum((-1) ** j * comb(t, j) * 2 ** (t - j) * factorial(n - j)
                      for j in range(t + 1)) // factorial(r)
    from_match = sum(comb(t, a) * 2 ** a * comb(k - 2 * t, b) * injection_count(r, a + b)
                     for a in range(t + 1) for b in range(k - 2 * t + 1))
    assert alternating == from_match
    return alternating


records = json.loads(Path(__file__).with_name("minimum-clique-census.json").read_text())
tested = 0
for row in records:
    k, r = row["k"], row["r"]
    for t in range(k // 2 + 1):
        assert verify(k, r, t) == row["minimum"][k * (k - 1) // 2 - t]
        tested += 1
for k in range(1, 21):
    for r in [1, 2, 5, 13, 72]:
        for t in range(k // 2 + 1):
            verify(k, r, t)
            tested += 1
print(tested)
