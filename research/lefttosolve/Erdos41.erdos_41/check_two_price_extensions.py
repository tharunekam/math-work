from fractions import Fraction
from itertools import combinations_with_replacement

ROWS = [
    ([0,3,8,26,43,107,210,375,506,571,723,1543,1833,2474,3049,3750,4539,5329,6169], Fraction(267, 289), 10124),
    ([0,3,8,26,43,107,210,324,366,696,992,1479,2031,2409,3086,3813,4361,5201,6312], Fraction(3813, 4096), 8791),
]


def first_extension(row):
    old = {sum(triple) for triple in combinations_with_replacement(row, 3)}
    pairs = [sum(pair) for pair in combinations_with_replacement(row, 2)]
    assert len(old) == 1330 and len(set(pairs)) == 190
    for x in range(row[-1] + 1, 3 * row[-1] + 1):
        new = {x + s for s in pairs} | {2 * x + s for s in row} | {3 * x}
        if len(new) == 210 and not old.intersection(new):
            assert len(old | new) == 1540
            return x
    raise AssertionError("no extension in range")


for row, price, expected in ROWS:
    assert max(Fraction(x, j ** 3) for j, x in enumerate(row, 1)) == price
    assert first_extension(row) == expected
    print(price, expected, max(price, Fraction(expected, 20 ** 3)))
second = ROWS[1][1]
next_price = min(Fraction(1 + second * j ** 3 // 1, j ** 3) for j in range(1, 20))
assert next_price == Fraction(3142, 3375)
print("least higher rank-19 price on the rational grid", next_price)
