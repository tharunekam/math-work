"""Verify a complete set of rows, optionally as the search produces them."""
import argparse
import csv
from itertools import accumulate
from math import isqrt
from operator import mul
from pathlib import Path
import sys
import time


def prime_by_trial(k):
    return k >= 2 and all(k % j for j in range(2, isqrt(k) + 1))


def squarefree(k):
    return all(k % (j * j) for j in range(2, isqrt(k) + 1))


def read_rows(directory):
    rows = {}
    for path in sorted(directory.glob('results*.csv')) + [directory / 'recovery.csv']:
        if not path.exists():
            continue
        with path.open(newline='') as f:
            for row in csv.reader(f):
                n = int(row[0])
                if n in rows:
                    raise ValueError(f'duplicate n={n} in {path}')
                rows[n] = row
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--watch', action='store_true')
    parser.add_argument('directory', type=Path, default=Path('.'), nargs='?')
    args = parser.parse_args()

    primes = [k for k in range(2, 7920) if prime_by_trial(k)]
    primorials = list(accumulate(primes, mul, initial=1))
    ranks = list(accumulate((squarefree(k) for k in range(1, 7920)), initial=0))
    expected = set(range(876, 1001))
    checked = {}
    while True:
        rows = read_rows(args.directory)
        if any(rows.get(n) != old for n, old in checked.items()):
            raise ValueError('previously checked row changed or disappeared')
        for n in sorted(rows.keys() - checked.keys()):
            row = rows[n]
            p, d, index, bits, status = map(int, row[1:6])
            if not (len(row) == 7 and n in expected and p == primes[n-1] and
                    1 <= d < p and squarefree(d) and index == ranks[d] and status == 1):
                raise ValueError(f'invalid row for n={n}')
            quotient, remainder = divmod(primorials[n], d)
            q = quotient - d
            if remainder or q.bit_length() != bits or pow(3, q, q) != 3:
                raise ValueError(f'witness verification failed for n={n}')
            checked[n] = row
        if set(checked) == expected:
            break
        if not args.watch:
            raise ValueError(f'missing rows for {sorted(expected - checked.keys())}')
        print(f'{len(checked)} of {len(expected)} passed', file=sys.stderr, flush=True)
        time.sleep(10)

    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(('n','p_n','d','eligible_tested','bits','gmp_status','elapsed_seconds'))
    out.writerows(checked[n] for n in sorted(checked))


if __name__ == '__main__':
    main()
