"""Verify the abstract seven-length countermodel to top-level counting tests."""

from collections import Counter
from itertools import combinations


SITES = range(16)


def length_class(x, y):
    delta = (x - y) % 16
    step = min(delta, 16 - delta)
    return 1 if step == 2 else step


def metric(x, y):
    # All positive values are in (16, 32) and obey strict triangle inequalities.
    return 0 if x == y else 16 + length_class(x, y)


def verify():
    within, cross = set(), set()
    shift_counts = {}
    for x, y in combinations(SITES, 2):
        delta = (y - x) % 16
        a, b = x % 4, y % 4
        (within if a == b else cross).add(length_class(x, y))
        witnesses = [p for p in SITES if metric(p, x) == metric(p, y)]
        expected = 2 if delta % 2 == 0 or min(delta, 16 - delta) in (1, 3) else 0
        assert len(witnesses) == expected
        shift_counts[delta] = len(witnesses)
        if a == b:
            assert delta in (4, 8, 12)
            expected_class = a if delta == 8 else (a + 2) % 4
            assert all(p % 4 == expected_class for p in witnesses)
        else:
            assert all(p % 4 not in (a, b) for p in witnesses)
        for p in SITES:
            if p not in (x, y):
                assert metric(x, y) < metric(x, p) + metric(p, y)
    assert within == {4, 8}
    assert cross == {1, 3, 5, 6, 7}
    assert Counter(p % 4 for p in SITES) == {i: 4 for i in range(4)}
    print(f'{len(SITES)} sites, {len(within | cross)} positive length labels')
    print(f'Within labels {sorted(within)}; across labels {sorted(cross)}')
    print('Witness counts for positive cyclic displacements 1 through 15:')
    print([shift_counts[i] for i in range(1, 16)])


if __name__ == '__main__':
    verify()
