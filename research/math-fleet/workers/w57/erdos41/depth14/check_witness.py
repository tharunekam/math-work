"""Independently check the rational objective and all unordered triple sums."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

row = (0, 1, 4, 26, 38, 83, 126, 300, 393, 546, 769, 1007, 1297, 1566)
assert all(a < b for a, b in zip(row, row[1:]))
triples = [sum(t) for t in combinations_with_replacement(row, 3)]
assert len(set(triples)) == comb(len(row) + 2, 3) == len(triples)
objective = max(Fraction(a, i**3) for i, a in enumerate(row, start=1))
assert objective == Fraction(1297, 2197)
print(f"{len(triples)} distinct sums; objective {objective}")
