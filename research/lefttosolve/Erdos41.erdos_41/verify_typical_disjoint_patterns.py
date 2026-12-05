"""Count pair-difference fibers and all shared-vertex translations on finite B3 data."""
from collections import Counter
from itertools import combinations, product

from verify_three_sum_pattern_copies import b3, planted


def check(colors):
    m = max(map(len, colors))
    for first, second in combinations(colors, 2):
        sums = [x + y for x, y in product(first, second)]
        assert len(sums) == len(set(sums))
        counts = Counter(x - y for x in sums for y in sums if x != y)
        assert max(counts.values(), default=0) <= m
    reps = {sum(v): set(v) for v in product(*colors)}
    collisions = Counter(y - x for x, u in reps.items() for y, v in reps.items()
                         if x != y and not u.isdisjoint(v))
    peak = max(collisions.values(), default=0)
    assert peak <= 3 * m ** 2
    return len(collisions), peak


def main():
    witness = (0, 3, 8, 27, 52, 92, 110, 232, 338, 490, 705, 887, 1188)
    assert b3(witness)
    cases = offsets = peak = 0
    for first in combinations(witness, 3):
        rest = [x for x in witness if x not in first]
        for other in (rest[:3], rest[::3]):
            third = [x for x in rest if x not in other]
            n, hi = check((first, other, third))
            cases += 1
            offsets += n
            peak = max(peak, hi)
    cols, _ = planted((0, 1, 4, 15, 24), (1, 4, 24), 3)
    n, hi = check(cols)
    print(f"{cases} finite colorings, {offsets} nonempty shared-vertex offset fibers, "
          f"largest observed fiber {peak}")
    print(f"planted 3 by 3: {n} nonempty shared-vertex offset fibers, largest {hi}")


if __name__ == "__main__":
    main()
