"""Replay disjoint-shell ordered moments using integer frequency histograms."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json


def b3(row):
    sums = [sum(t) for t in combinations_with_replacement(row, 3)]
    return len(sums) == len(set(sums))


def mixed_counts(row):
    count = 0
    for mask in range(1, 2 ** len(row) - 1):
        a = [x for i, x in enumerate(row) if (mask >> i) & 1]
        b = [x for i, x in enumerate(row) if not (mask >> i) & 1]
        frequency = Counter(x + y + z for x, y, z in product(a, a, b))
        observed = sum(m*m for m in frequency.values())
        expected = (2*len(a)**2 - len(a))*len(b)
        assert observed == expected
        count += 1
    return count


def three_colors(row):
    count = 0
    for labels in product(range(3), repeat=len(row)):
        cells = [[x for x, c in zip(row, labels) if c == i] for i in range(3)]
        if not all(cells):
            continue
        values = [sum(t) for t in product(*cells)]
        assert len(set(values)) == len(values)
        count += 1
    return count


def main():
    result = {"rows": 0, "ordered_two_color_splits": 0, "ordered_three_color_splits": 0}
    examples = [list(row) for n in range(2, 6) for tail in combinations(range(1, 19), n-1)
                if b3(row := (0, *tail))]
    examples += [[0,4,7,27,32,93,137], [0,3,8,26,43,107,161]]
    for row in examples:
        assert b3(row)
        result["rows"] += 1
        result["ordered_two_color_splits"] += mixed_counts(row)
        result["ordered_three_color_splits"] += three_colors(row)
    clipping_margin = Fraction(1,2)-Fraction(10,80)-Fraction(3,80)
    assert clipping_margin == Fraction(27,80) and clipping_margin >= Fraction(1,4)
    assert 64 * 288 == 18432
    assert 16 * Fraction(2, 64) == Fraction(1, 2)
    result["clipped_margin_in_r"] = str(clipping_margin)
    result["information_divisor"] = 18432
    result["sha256"] = sha256(open(__file__, "rb").read()).hexdigest()
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

