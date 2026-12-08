"""Realize prescribed pairs of signed hole profiles on square boards."""
from collections import Counter, defaultdict
from itertools import product
import json


def axis_profiles(holes, bias):
    """List six counts indexed by residue and opposite-coordinate parity."""
    for shift in range(-holes, holes + 1):
        charges = [shift + (residue < bias) for residue in range(3)]
        slack = holes - sum(abs(charge) for charge in charges)
        if slack < 0 or slack % 2:
            continue
        pairs = slack // 2
        for first in range(pairs + 1):
            for second in range(pairs - first + 1):
                extras = (first, second, pairs - first - second)
                bins = []
                for charge, extra in zip(charges, extras):
                    bins.extend((extra + max(charge, 0), extra + max(-charge, 0)))
                yield tuple(bins)


def tokens(profile):
    return [i for i, count in enumerate(profile) for _ in range(count)]


def labels(row, col):
    return 2 * (row % 3) + col % 2, 2 * (col % 3) + row % 2


def replay(holes, bias):
    sides = [n for n in range(30) if n * n % 5 == holes % 5
             and (n % 2) * (n % 3) == bias]
    n = next(n for n in range(17, 47) if n % 30 in sides)
    pool = defaultdict(list)
    for row, col in product(range(n), repeat=2):
        pool[labels(row, col)].append((row, col))
    profiles = list(axis_profiles(holes, bias))
    assert len(profiles) == len(set(profiles))
    assert len(pool) == 36 and min(map(len, pool.values())) >= 9
    assert max(map(max, profiles)) <= 6
    odd_counts = sorted({sum(p[1::2]) for p in profiles})
    assert odd_counts == [o for o in range(holes + 1)
                          if (2 * o + bias - holes) % 3 == 0]
    count = checked_cells = 0
    for a, b in product(profiles, repeat=2):
        used = Counter()
        cells = set()
        for key in zip(tokens(a), tokens(b)):
            cells.add(pool[key][used[key]])
            used[key] += 1
        assert len(cells) == holes
        row_bins = [0] * 6
        col_bins = [0] * 6
        for row, col in cells:
            i, j = labels(row, col)
            row_bins[i] += 1
            col_bins[j] += 1
        assert tuple(row_bins) == a and tuple(col_bins) == b
        count += 1
        checked_cells += len(cells)
    return dict(holes=holes, bias=bias, side_residues=sides, test_side=n,
                axis_profiles=len(profiles), odd_counts=odd_counts,
                profile_pairs=count, checked_cells=checked_cells)


def check_all():
    cases = [replay(h, b) for h, b in product((10, 11), range(3))]
    assert [c['profile_pairs'] for c in cases] == [1089, 841, 841, 1296, 1444, 1444]
    assert sum(c['profile_pairs'] for c in cases) == 6955
    assert sum(c['checked_cells'] for c in cases) == 73734
    return cases


if __name__ == '__main__':
    print(json.dumps(check_all(), indent=2))
