"""Polarize the independent third-order queue recurrence at the 22-stage example."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path

third_cumulant = run_path(str(Path(__file__).with_name("check-stage-third-obstruction.py")))["third_cumulant"]
size = 22
prefixes = (2, 11, 22)
total = Fraction()
for order in range(1, 4):
    for subset in combinations(prefixes, order):
        weights = tuple(sum(stage <= prefix for prefix in subset) for stage in range(1, size + 1))
        total += (-1) ** (3 - order) * third_cumulant(size, weights)
mixed = total / 6
poles = 2 * sum(Fraction(h, size - i + h) ** 3 for i in (1, 2) for h in range(1, i + 1))
assert mixed == Fraction(1177652297, 613434261440)
assert poles == Fraction(93997, 49305564)
assert mixed - poles == Fraction(31591397, 2366103579840)
print(f"22-stage prefix cumulant excess = {mixed - poles}")
