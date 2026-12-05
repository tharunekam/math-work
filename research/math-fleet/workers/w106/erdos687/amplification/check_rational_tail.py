"""Exhaustive integer replay for weighted covers of finite labelled sites."""

from itertools import product
from math import prod


PARAMETERS = ((1, 1), (1, 2), (2, 3), (3, 2), (4, 1), (2, 4))


def count_profiles(site_count, colour_counts):
    alphabets = tuple(range(size) for size in colour_counts)
    assignments = tuple(product(*alphabets))
    profiles = 0
    impossible = 0
    certificates = 0
    for rows in product(*(product(alphabet, repeat=site_count) for alphabet in alphabets)):
        occupancy = tuple(tuple(row.count(c) for c in alphabet)
                          for row, alphabet in zip(rows, alphabets))
        cap = max((count for row in occupancy for count in row), default=1)
        cap = max(1, cap)
        capacity = len(rows) * cap
        covers = sum(all(any(row[t] == colour for row, colour in zip(rows, assignment))
                         for t in range(site_count)) for assignment in assignments)
        profiles += 1
        if site_count > capacity:
            assert covers == 0
            impossible += 1
            continue
        for a, b in PARAMETERS:
            observed_weight = sum(prod(b*cap + a*counts[c]
                                       for counts, c in zip(occupancy, assignment))
                                  for assignment in assignments)
            total_weight = prod(b*p*cap + a*site_count for p in colour_counts)
            assert observed_weight == total_weight
            left = covers**cap * cap**capacity * b**(capacity-site_count) * (a+b)**site_count
            assert left <= total_weight**cap
            certificates += 1
    return profiles, impossible, certificates


if __name__ == '__main__':
    checked = 0
    for cap in range(1, 33):
        for hits in range(cap + 1):
            for a, b in PARAMETERS:
                assert (b*cap + a*hits)**cap >= cap**cap * (a+b)**hits * b**(cap-hits)
                checked += 1
    print(f'{checked} integer row inequalities for 1 <= L <= 32 and six parameter pairs')
    totals = [0, 0, 0]
    for m, sizes in ((0, ()), (1, ()), (0, (2, 3)), (4, (3,)), (3, (2, 2, 3)),
                     (4, (2, 3)), (5, (2, 2))):
        stats = count_profiles(m, sizes)
        totals = [x + y for x, y in zip(totals, stats)]
        print(f'm={m}, alphabet sizes={sizes}: {stats[0]} profiles, '
              f'{stats[1]} over capacity, {stats[2]} integer certificates')
    assert 3**2 > 2 * 2**2
    print(f'total: {totals[0]} profiles, {totals[1]} over-capacity zero-cover cases, '
          f'{totals[2]} full parameter certificates')
    print('R = log 2, lambda = 1/2: 3^2 > 2 * 2^2 verifies a positive rate')
