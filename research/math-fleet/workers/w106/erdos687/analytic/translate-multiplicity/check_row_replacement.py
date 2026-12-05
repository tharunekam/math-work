"""Enumerate arbitrary label maps, including patterns with repeated colours."""
from itertools import product
from math import comb, prod


def row_masks(labels, size):
    masks = [0] * size
    for site, label in enumerate(labels):
        masks[label] |= 1 << site
    return masks


def cover_count(rows, needed):
    return sum((a | b | c) == needed for a in rows[0]
               for b in rows[1] for c in rows[2])


def check(m, sizes):
    needed = 2**m - 1
    maps = [[row_masks(labels, p) for labels in product(range(p), repeat=m)]
            for p in sizes]
    separated = [row_masks(range(m), p) for p in sizes]
    minimum = cover_count(separated, needed)
    assert minimum == sum((-1)**j * comb(m, j) * prod(p - j for p in sizes)
                          for j in range(m + 1))
    profiles = comparisons = ties = 0
    for rows in product(*maps):
        original = cover_count(rows, needed)
        assert minimum <= original
        for index in range(len(rows)):
            replaced = list(rows)
            replaced[index] = separated[index]
            assert cover_count(replaced, needed) <= original
            comparisons += 1
        ties += int(original == minimum)
        profiles += 1
    print(f'm={m}, alphabets={sizes}: {profiles} profiles, {comparisons} '
          f'one-row replacements; minimum={minimum}, attained {ties} times')


if __name__ == '__main__':
    for case in ((0, (2, 3, 4)), (1, (2, 3, 4)), (2, (2, 3, 4)),
                 (3, (3, 3, 3)), (3, (3, 3, 4))):
        check(*case)
