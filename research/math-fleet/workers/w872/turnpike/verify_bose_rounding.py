"""Count rounding collisions on six distinct labels for two fixed rational slopes."""

from collections import defaultdict
from itertools import combinations

from verify_bose_insertions import bose


def census(q, numerator, denominator, nearest):
    marks, *_ = bose(q)
    offset = denominator if nearest else 0
    rounded = [(2*numerator*x+offset) // (2*denominator) for x in marks]
    by_sum = defaultdict(list)
    for triple in combinations(range(q), 3):
        values = tuple(rounded[i] for i in triple)
        if len(set(values)) == 3:
            by_sum[sum(values)].append(triple)
    total = unit = packed = 0
    used = set()
    for triples in by_sum.values():
        for left, right in combinations(triples, 2):
            support = set(left+right)
            if len({rounded[i] for i in support}) != 6:
                continue
            total += 1
            old_gap = sum(marks[i] for i in left) - sum(marks[i] for i in right)
            assert old_gap
            unit += abs(old_gap) == 1
            if not used.intersection(support):
                used.update(support)
                packed += 1
    return total, unit, packed


if __name__ == "__main__":
    print("q  slope  rule     unordered-collisions  unit-old-gap  greedy-disjoint")
    for q in (19, 43, 61):
        for num, den in ((2, 3), (10, 11)):
            for nearest in (False, True):
                rule = "nearest" if nearest else "floor"
                total, unit, packed = census(q, num, den, nearest)
                print(q, f"{num}/{den}", rule, total, unit, packed)
