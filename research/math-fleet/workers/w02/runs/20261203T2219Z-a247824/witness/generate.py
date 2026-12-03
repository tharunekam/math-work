#!/usr/bin/env python3
"""Compute and cross-check numerical witnesses for A247824, n = 1,...,300.

Run python3 generate.py to reproduce the certificate and receipt. To compare
against the original full OEIS b-file, add --published PATH_TO_BFILE.
Positive integer p_k is stored at offset k-1 in the JSON prime list.
"""
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parent
TARGET = 'OeisA247824.conjecture_1.R1.H1.R1.H1'
COUNT = 300


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if prime[d]:
            start = d * d
            prime[start::d] = bytes((limit - start) // d + 1)
    return [n for n in range(2, limit + 1) if prime[n]]


def find_witnesses(primes):
    witnesses = []
    for n in range(1, COUNT + 1):
        pn = primes[n - 1]
        witness = next((m for m, pm in enumerate(primes, 1)
                        if (pn + pm) % (n + m) == 0), None)
        if witness is None:
            return None
        witnesses.append(witness)
    return witnesses


def trial_division_prefix(limit):
    # Do not consult sieve flags or a previously generated prime list.
    return [n for n in range(2, limit + 1)
            if all(n % d != 0 for d in range(2, isqrt(n) + 1))]


def verify_rows(witnesses, independent_primes):
    rows = []
    for n, m in enumerate(witnesses, 1):
        pn, pm = independent_primes[n - 1], independent_primes[m - 1]
        divisor = n + m
        quotient, remainder = divmod(pn + pm, divisor)
        if m < 1 or remainder or pn + pm != quotient * divisor:
            raise ValueError(f'divisibility fails at n={n}, m={m}')
        if any(divmod(pn + independent_primes[j - 1], n + j)[1] == 0
               for j in range(1, m)):
            raise ValueError(f'witness at n={n} is not least')
        rows.append((n, m, pn, pm, divisor, quotient))
    return rows


def published_prefix(path):
    rows = []
    for line in path.read_text(encoding='utf-8').splitlines():
        line = line.partition('#')[0].strip()
        if not line:
            continue
        n, m = map(int, line.split())
        if n != len(rows) + 1:
            raise ValueError(f'unexpected index {n} in {path}')
        rows.append(m)
        if len(rows) == COUNT:
            return rows
    raise ValueError(f'{path} does not contain all {COUNT} rows')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--published', type=Path, default=ROOT / 'sun-first-300.txt')
    args = parser.parse_args()

    # Grow the sieve until every n has a witness. Neither the OEIS table nor
    # its maximum witness is an input to this search.
    limit = 4096
    while True:
        candidates = sieve(limit)
        witnesses = find_witnesses(candidates)
        if witnesses is not None:
            break
        limit *= 2
    primes = candidates[:max(COUNT, max(witnesses))]
    independently_generated = trial_division_prefix(primes[-1])
    if independently_generated != primes:
        raise ValueError('the sieve and trial division disagree on the prime prefix')
    rows = verify_rows(witnesses, independently_generated)
    if published_prefix(args.published) != witnesses:
        raise ValueError('the computed witnesses and published table differ')

    certificate_path = ROOT / 'certificate.json'
    data = {'target': TARGET, 'first_n': 1, 'last_n': COUNT,
            'witnesses': witnesses, 'primes': primes}
    certificate_path.write_text(json.dumps(data, separators=(',', ':')) + '\n')
    row_path = ROOT / 'rows.csv'
    row_path.write_text('n,m,p_n,p_m,n_plus_m,quotient\n' + ''.join(
        ','.join(map(str, row)) + '\n' for row in rows))
    max_witness = max(witnesses)
    receipt = {
        'target': TARGET, 'status': 'independently_cross_checked_numerical_evidence',
        'scope': 'Existence of positive witnesses for 1 <= n <= 300; no Lean verdict.',
        'n_range': [1, COUNT], 'divisibility_rows_passed': len(rows),
        'published_witnesses_matched': COUNT,
        'published_author': 'Zhi-Wei Sun',
        'published_url': 'https://oeis.org/A247824/b247824.txt',
        'independent_checks': [
            'Sieve of Eratosthenes and increasing exhaustive m search from 1.',
            'Independent trial division by every integer from 2 through isqrt(x) for each x through the largest required prime.',
            'Verified all rows by integer quotient and product identity, and ruled out every smaller m separately by division.',
            'Compared all independently computed least witnesses to the published b-file.'
        ],
        'distinct_witness_indices': len(set(witnesses)),
        'largest_witness_index': max_witness,
        'indices_attaining_largest_witness': [n for n, m in enumerate(witnesses, 1) if m == max_witness],
        'largest_prime': primes[-1], 'prime_prefix_length': len(primes),
        'largest_n_prime': primes[COUNT - 1],
        'smallest_possible_worst_witness_index': max_witness,
        'reason_for_optimality': 'Every row uses its least positive witness. Any witness for a row attaining the maximum must be at least that maximum.',
        'indexing': 'witnesses[n-1] = m and primes[k-1] is the k-th prime, so primes[0] = 2.',
        'sha256': {p.name: digest(p) for p in [certificate_path, row_path, ROOT/'generate.py', ROOT/'sun-first-300.txt', ROOT/'source.json']}
    }
    (ROOT/'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(f'{len(rows)} rows agree; largest m={max_witness}, largest prime={primes[-1]}')


if __name__ == '__main__':
    main()
