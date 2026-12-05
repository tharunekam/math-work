"""Check the gap distributions, all diagonal counts, and all maximal starts at 59."""
import argparse
import csv
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)

def survivor_profile(x, initial, primes):
    sites = [n for n in range(1, x + 1)
             if all(n % p != r for p, r in zip(primes, initial))]
    # Translating or reflecting all sites permutes the residue choices at every prime.
    shape = tuple(n - sites[0] for n in sites)
    reflected = tuple(sites[-1] - n for n in reversed(sites))
    remaining = tuple(p for p in primes if 5 < p <= x)
    return counts_on_sites(min(shape, reflected), remaining)


@lru_cache(maxsize=64)
def counts_on_sites(sites, remaining):
    full = (1 << len(sites)) - 1
    states = {full: 1}
    singleton_primes = []
    for p in remaining:
        if len({n % p for n in sites}) == len(sites):
            singleton_primes.append(p)
            continue
        masks = [0] * p
        for i, n in enumerate(sites):
            masks[n % p] |= 1 << i
        choices = Counter(masks)
        next_states = defaultdict(int)
        for survivors, ways in states.items():
            for covered, multiplicity in choices.items():
                next_states[survivors & ~covered] += ways * multiplicity
        states = next_states

    counts = Counter()
    for mask, ways in states.items():
        counts[mask.bit_count()] += ways
    # These primes are injective on the initial sites and on every subset.
    # Their independent choices can be processed after the other primes.
    for p in singleton_primes:
        next_counts = Counter()
        for size, ways in counts.items():
            assert size <= p
            next_counts[size] += (p - size) * ways
            if size:
                next_counts[size - 1] += size * ways
        counts = next_counts
    assert sum(counts.values()) == prod(remaining)
    return counts

def diagonal_profile(x, initial):
    return survivor_profile(x, initial, PRIMES)[0]


def predicted_variance_jump(p, old_primes):
    period = prod(old_primes)
    weighted_sum = 0
    for e in range(2, p, 2):
        if period % e:
            continue
        n = (p - 1) // e
        weight = prod(q - 2 for q in old_primes if e % q)
        weighted_sum += weight * n * (e * (n + 1) - p)
    return Fraction(2 * weighted_sum, p * period)


def check_occupancy(source, histograms):
    primes = PRIMES + (61,)
    bins = defaultdict(dict)
    with source.open(newline='') as stream:
        reader = csv.DictReader(stream)
        assert reader.fieldnames == ['cutoff', 'units', 'starts']
        for row in reader:
            x, units, starts = (int(row[k]) for k in reader.fieldnames)
            assert x in range(5, 67) and 0 <= units <= x and starts > 0
            assert units not in bins[x]
            bins[x][units] = starts
    assert set(bins) == set(range(5, 67))
    previous_mean = previous_variance = previous_empty = None
    prime_steps = 0
    for x in range(5, 67):
        direct = Counter()
        for residues in product(range(2), range(3), range(5)):
            direct.update(survivor_profile(x, residues, primes))
        expected = bins[x]
        assert {k: n for k, n in direct.items() if n} == expected, x
        factors = [p for p in primes if p <= x]
        assert sum(expected.values()) == prod(factors)
        assert sum(k * n for k, n in expected.items()) == x * prod(p - 1 for p in factors)
        pairs = sum((x - d) * prod(p - (1 if d % p == 0 else 2) for p in factors)
                    for d in range(1, x))
        assert sum((k * (k - 1) // 2) * n for k, n in expected.items()) == pairs
        period = prod(factors)
        mean = Fraction(sum(k * n for k, n in expected.items()), period)
        variance = Fraction(2 * pairs, period) + mean - mean * mean
        empty_fraction = Fraction(expected.get(0, 0), period)
        if x > 5 and x == factors[-1]:
            previous_primes = factors[:-1]
            jump = variance - previous_variance
            assert previous_mean == mean
            assert jump == predicted_variance_jump(x, previous_primes)
            old_period = prod(previous_primes)
            lower = Fraction((x - 1) * prod(q - 2 for q in previous_primes if q > 2), x * old_period)
            upper = Fraction(2 * prod(q - 1 for q in previous_primes), old_period)
            assert 0 < lower <= jump < upper
            assert empty_fraction > previous_empty
            prime_steps += 1
        previous_mean, previous_variance, previous_empty = mean, variance, empty_fraction
        if factors[-1] in histograms:
            assert expected.get(0, 0) == nonunits_at_length(histograms[factors[-1]], x)
    assert prime_steps == 15
    print(f'{sum(map(len, bins.values()))} positive bins checked across 62 cutoffs.')
    print('Both CRT moments agree at each cutoff; all 15 prime-step variance differences agree exactly.')


def nonunits_at_length(gaps, length):
    return sum(max(0, g - length) * n for g, n in gaps.items())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--windows', type=Path, help='CSV output from windows.cpp')
    parser.add_argument('--occupancy', type=Path, help='diagonal occupancy CSV from moments.c')
    args = parser.parse_args()
    earlier = json.loads((HERE.parent / 'distribution.json').read_text())
    tables = json.loads((HERE / 'periods.json').read_text())
    assert list(map(int, tables)) == [31, 37, 41, 43, 47, 53, 59]
    histograms = {}
    for key, table in earlier.items():
        histograms[int(key)] = {int(g): n for g, n in table['gaps'].items()}
    for key, table in tables.items():
        p = int(key)
        factors = [q for q in PRIMES if q <= p]
        period = prod(factors)
        phi = prod(q - 1 for q in factors)
        gaps = {int(g): int(n) for g, n in table['gaps'].items()}
        assert list(gaps) == list(range(2, max(gaps) + 1, 2))
        assert all(n >= 0 for n in gaps.values()) and gaps[max(gaps)] > 0
        assert int(table['phi']) == phi == sum(gaps.values())
        assert int(table['period']) == period == sum(g * n for g, n in gaps.items())
        if p in histograms:
            assert {g:n for g,n in gaps.items() if n} == histograms[p]
        histograms[p] = gaps
    if args.occupancy:
        check_occupancy(args.occupancy, histograms)
    else:
        for x in range(5, 61):
            p = max(q for q in PRIMES if q <= x)
            actual = sum(diagonal_profile(x, residues)
                         for residues in product(range(2), range(3), range(5)))
            assert actual == nonunits_at_length(histograms[p], x), x
    period = prod(PRIMES)
    starts = list(map(int, (HERE / 'starts59.txt').read_text().splitlines()))
    assert starts == sorted(set(starts)) and len(starts) == histograms[59][118]
    assert set(starts) == {(-start - 118) % period for start in starts}
    for start in starts:
        assert 0 <= start < period
        assert gcd(start, period) == gcd(start + 118, period) == 1
        assert all(gcd(start + i, period) > 1 for i in range(1, 118))
    if args.windows:
        expected = {(int(p), h): nonunits_at_length(histograms[int(p)], h)
                    for p in tables for h in range(0, max(histograms[int(p)]) + 1, 2)}
        with args.windows.open(newline='') as source:
            for row in csv.DictReader(source):
                key = (int(row['prime']), int(row['length']))
                assert expected.pop(key) == int(row['empty_starts']), key
        assert not expected, expected.keys()
        print('All 313 independently counted even-length windows match the gap distributions.')
    print('Seven complete gap distributions, 56 independent diagonal counts, and 60 maximal starts verified.')

if __name__ == '__main__':
    main()
