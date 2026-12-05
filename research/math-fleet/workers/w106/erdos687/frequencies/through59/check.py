"""Check the gap distributions, all diagonal counts, and all maximal starts at 59."""
import argparse
import csv
import json
from collections import Counter, defaultdict
from itertools import product
from math import gcd, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)

def diagonal_profile(x, initial):
    sites = [n for n in range(1, x + 1)
             if all(n % p != r for p, r in zip(PRIMES, initial))]
    full = (1 << len(sites)) - 1
    states = {full: 1}
    remaining = [p for p in PRIMES if 5 < p <= x]
    for p in remaining:
        if 2 * p >= x:
            break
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
    for p in remaining:
        if 2 * p < x:
            continue
        # All sites have the same parity. Equal residues would be at least 2p apart.
        next_counts = Counter()
        for size, ways in counts.items():
            assert size <= p
            next_counts[size] += (p - size) * ways
            if size:
                next_counts[size - 1] += size * ways
        counts = next_counts
    assert sum(counts.values()) == prod(remaining)
    return counts[0]

def nonunits_at_length(gaps, length):
    return sum(max(0, g - length) * n for g, n in gaps.items())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--windows', type=Path, help='CSV output from windows.cpp')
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
