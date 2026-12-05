"""Enumerate all distinct-oblong inventories that tile one square of side at most 16."""
from functools import lru_cache


def tileable(side, labels):
    full = (1 << side) - 1

    @lru_cache(None)
    def visit(rows, remaining):
        if not remaining:
            return all(row == full for row in rows)
        y = next(i for i, row in enumerate(rows) if row != full)
        free = full ^ rows[y]
        x = (free & -free).bit_length() - 1
        # The leftmost vacancy on the lowest unfilled row must be the lower
        # left corner of its tile. Every earlier neighbor is full or outside.
        for k in remaining:
            for w, h in ((k, k + 1), (k + 1, k)):
                if x + w > side or y + h > side:
                    continue
                stripe = ((1 << w) - 1) << x
                if any(row & stripe for row in rows[y:y + h]):
                    continue
                new = rows[:y] + tuple(row | stripe for row in rows[y:y + h]) + rows[y + h:]
                if visit(new, tuple(t for t in remaining if t != k)):
                    return True
        return False

    return visit((0,) * side, labels)


def classify(side):
    from itertools import combinations
    candidates = 0
    witnesses = []
    for card in range(1, side):
        for labels in combinations(range(1, side), card):
            if sum(k * (k + 1) for k in labels) == side ** 2:
                candidates += 1
                if tileable(side, labels):
                    witnesses.append(labels)
    return candidates, witnesses


if __name__ == "__main__":
    for side in range(2, 17, 2):
        print(side, *classify(side))
