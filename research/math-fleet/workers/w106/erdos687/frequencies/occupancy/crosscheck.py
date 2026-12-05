"""Independently check the diagonal unit counts by gcds, CRT moments and gap counts."""
import csv
import json
from itertools import combinations
from math import comb, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
CUTOFFS = range(5, 67)
PRIMES = tuple(n for n in range(2, CUTOFFS.stop)
               if all(n % d for d in range(2, isqrt(n) + 1)))


def load_counts():
    counts = {x: {} for x in CUTOFFS}
    with (HERE / 'diagonal-occupancy.csv').open(newline='') as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != ['cutoff', 'units', 'starts']:
            raise ValueError('unexpected occupancy CSV header')
        for row in reader:
            x, units, starts = (int(row[key]) for key in reader.fieldnames)
            if x not in counts or not 0 <= units <= x or starts <= 0 or units in counts[x]:
                raise ValueError(f'invalid or repeated occupancy bin at ({x}, {units})')
            counts[x][units] = starts
    if any(not bins for bins in counts.values()):
        raise ValueError('missing cutoff in occupancy table')
    return counts


def check_direct(counts):
    """Count each start of each full period at X = 5, ..., 22."""
    checked = 0
    for prime in (5, 7, 11, 13, 17, 19):
        next_prime = next(p for p in PRIMES if p > prime)
        period = prod(p for p in PRIMES if p <= prime)
        # Extra sites at the right implement windows that wrap around the period.
        units = bytearray(gcd(i, period) == 1 for i in range(period + next_prime))
        for x in range(prime, next_prime):
            bins = [0] * (x + 1)
            size = sum(units[1:x + 1])
            bins[size] = 1
            for start in range(1, period):
                size += units[start + x] - units[start]
                bins[size] += 1
            if {k: n for k, n in enumerate(bins) if n} != counts[x]:
                raise ValueError(f'cyclic gcd enumeration disagrees at X={x}')
            checked += period
    return checked


def crt_moment(x, primes, order):
    """Sum binomial(N, order) over starts, where N is the window occupancy."""
    if order == 0:
        return prod(primes)
    total = 0
    # A marked subset can be translated so that its first site is 0.
    # A pattern of span d has X-d placements in the length-X window. For
    # each prime, the start must avoid the negatives of its marked residues.
    for rest in combinations(range(1, x), order - 1):
        offsets = (0, *rest)
        choices = prod(p - len({offset % p for offset in offsets}) for p in primes)
        total += (x - offsets[-1]) * choices
    return total


def check_moments(counts):
    checked = 0
    for x, bins in counts.items():
        primes = [p for p in PRIMES if p <= x]
        for order in range(5 if x in (59, 61) else 4):
            from_table = sum(comb(k, order) * n for k, n in bins.items())
            if from_table != crt_moment(x, primes, order):
                raise ValueError(f'CRT moment of order {order} disagrees at X={x}')
            checked += 1
    return checked


def check_prime_steps(counts):
    earlier = json.loads((HERE.parent / 'distribution.json').read_text())
    later = json.loads((HERE.parent / 'through59' / 'periods.json').read_text())
    tables = earlier | later
    checked = 0
    for previous, prime in zip(PRIMES, PRIMES[1:]):
        if prime - 1 not in counts:
            continue
        new = counts[prime]
        # At fixed length p the new prime deletes one uniformly chosen site.
        # If the old count is k, p-k lifts retain k and k lifts retain k-1.
        # The old wheel contains 2, so every old window has a nonunit. Some
        # lift preserves its occupancy, hence the largest bin stays the same.
        old = [0] * (max(new) + 2)
        for k in range(max(new), -1, -1):
            old[k], rem = divmod(new.get(k, 0) - (k + 1) * old[k + 1], prime - k)
            if rem or old[k] < 0:
                raise ValueError(f'fixed-length lifting fails at prime {prime}, bin {k}')
        if sum(old) != prod(q for q in PRIMES if q < prime):
            raise ValueError(f'wrong period after removing prime {prime}')

        gaps = {int(g): int(n) for g, n in tables[str(previous)]['gaps'].items()}
        empty = sum(max(0, g - prime) * n for g, n in gaps.items())
        long_gaps = sum(n for g, n in gaps.items() if g >= prime)
        # A gap of size g contributes max(0,g-p) empty windows of length p.
        # Shortening by one adds exactly one such window per gap of size >= p.
        previous_empty = counts[prime - 1].get(0, 0)
        if (old[0] != empty or previous_empty != empty + long_gaps
                or new.get(0, 0) != prime * empty + old[1]):
            raise ValueError(f'gap census disagrees with the lift at prime {prime}')
        jump = new.get(0, 0) - prime * previous_empty
        if jump != old[1] - prime * long_gaps or jump <= 0:
            raise ValueError(f'empty-probability increase fails at prime {prime}')
        checked += 1
    return checked


def main():
    counts = load_counts()
    windows = check_direct(counts)
    moments = check_moments(counts)
    steps = check_prime_steps(counts)
    print(f'Checked {windows:,} cyclic gcd windows (X=5..22), '
          f'{moments} CRT moments (X=5..66), and {steps} prime-step gap identities.')


if __name__ == '__main__':
    main()
