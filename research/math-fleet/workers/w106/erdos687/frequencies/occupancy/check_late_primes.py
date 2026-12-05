"""Check late-prime thinning and a strict reverse empty-window transition."""
import csv
from collections import Counter, defaultdict
from math import factorial, gcd, prod
from pathlib import Path


def add_prime(counts, q):
    after = Counter()
    for k, n in counts.items():
        assert 0 <= k < q
        after[k] += (q - k) * n
        if k:
            after[k - 1] += k * n
    return after


def excess(counts, t):
    return sum(max(k - t, 0) * n for k, n in counts.items())


def read_diagonals():
    bins = defaultdict(Counter)
    with Path(__file__).with_name('diagonal-occupancy.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            bins[int(row['cutoff'])][int(row['units'])] = int(row['starts'])
    return bins


def check_extensions(p, old, new, extra):
    # The periods on the two sides have ratio p before and after every extension.
    top = max(max(old), max(new))
    before = [excess(new, t) - p * excess(old, t) for t in range(top + 2)]
    assert before[0] == 0
    for q in extra:
        assert q > p
        old, new = add_prime(old, q), add_prime(new, q)
        after = [excess(new, t) - p * excess(old, t) for t in range(top + 2)]
        for t in range(top + 1):
            assert after[t] == (q - t - 1) * before[t] + t * before[t + 1]
        assert after[1] == new[0] - p * old[0]
        before = after
    return old, new


def hist_by_gcd(modulus, length):
    return Counter(sum(gcd(b + i, modulus) == 1 for i in range(1, length + 1))
                   for b in range(modulus))


def direct_empty(modulus, length):
    # Start and end on a unit. The gaps between them cover exactly one period.
    prev = 1
    empty = 0
    for n in range(2, modulus + 2):
        if gcd(n, modulus) == 1:
            empty += max(n - prev - length, 0)
            prev = n
    return empty


def main():
    bins = read_diagonals()
    primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    tests = 0
    for p in primes:
        old, new = bins[p - 1], bins[p]
        top = max(max(old), max(new))
        assert sum(new.values()) == p * sum(old.values())
        for t in range(1, top):
            assert excess(new, t) > p * excess(old, t)
            tests += 1
        for extra in ((67,), (71, 73), (67, 71, 73, 79)):
            bigger_old, bigger_new = check_extensions(p, old, new, extra)
            for t in range(1, top):
                after = excess(bigger_new, t) - p * excess(bigger_old, t)
                initial = excess(new, t) - p * excess(old, t)
                assert after >= initial * prod(q - t - 1 for q in extra) > 0
    assert tests == 124
    old, new = hist_by_gcd(21, 10), hist_by_gcd(231, 11)
    assert old == {4: 1, 5: 6, 6: 12, 7: 2}
    assert new == {4: 10, 5: 84, 6: 102, 7: 32, 8: 3}
    assert [excess(new, t) - 11 * excess(old, t) for t in range(9)] == [0,0,0,0,0,-1,16,3,0]
    extra = (13, 17, 19, 23)
    bigger_old, bigger_new = check_extensions(11, old, new, extra)
    small_period = 21 * prod(extra)
    large_period = 11 * small_period
    assert sum(bigger_old.values()) == small_period and sum(bigger_new.values()) == large_period
    assert bigger_old[0] == direct_empty(small_period, 10) == factorial(4)
    assert bigger_new[0] == direct_empty(large_period, 11) == 10 * factorial(4)
    print(f'{tests} strict initial threshold checks; three common extensions at each of 15 prime steps.')
    print(f'Direct scan: {bigger_old[0]} empty starts among {small_period:,}; '
          f'{bigger_new[0]} among {large_period:,} after adding 11.')


if __name__ == '__main__':
    main()
