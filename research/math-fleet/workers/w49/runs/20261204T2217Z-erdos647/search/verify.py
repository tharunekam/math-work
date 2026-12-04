"""Replay a search certificate with separate sieve, factorization and prime checks."""
import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

import numpy as np


def read_powers(raw):
    powers = {int(p): e for p, e in raw.items()}
    assert all(p >= 2 and isinstance(e, int) and e > 0 for p, e in powers.items())
    return powers


def product(powers):
    return math.prod(p ** e for p, e in powers.items())


def check_primes(raw):
    entries = sorted((int(p), proof) for p, proof in raw.items())
    assert entries[0] == (2, {'base': True})
    proved = {2}
    for p, proof in entries[1:]:
        powers = read_powers(proof['p_minus_one'])
        witnesses = {int(q): int(a) for q, a in proof['witness_by_prime'].items()}
        assert p not in proved and product(powers) == p - 1
        assert set(witnesses) == set(powers) and set(powers) <= proved
        for q, a in witnesses.items():
            assert 1 < a < p and pow(a, p - 1, p) == 1
            assert math.gcd(pow(a, (p - 1) // q, p) - 1, p) == 1
        proved.add(p)
    return proved


def independently_sieve(w):
    a, t0, count = w['A'], w['start_t'], w['count']
    assert count > 0 and w['start_n'] == a * t0 and w['end_n'] == a * (t0 + count - 1)
    ks = w['sieve_shifts']
    assert len(ks) == len(set(ks)) and all(0 < k <= 24 for k in ks)
    bound = w['sieve_prime_bound']
    primes = [p for p in range(2, bound + 1)
              if a % p and all(p % d for d in range(2, math.isqrt(p) + 1))]
    assert len(primes) == w['sieve_prime_count']
    for k in ks:
        assert a % k == 0
        assert 4 * sum(k % j == 0 for j in range(1, k + 1)) > k + 2
        assert (k * bound) ** 2 < w['start_n'] - k
    # Slice t for each forced prime divisor of (a/k)*t - 1.
    # Generate rules shift-first, with descending primes, then visit larger chunks.
    rules = [(p, pow(a // k, -1, p)) for k in reversed(ks) for p in reversed(primes)]
    chunk = 2 ** 22
    for lo in range(t0, t0 + count, chunk):
        length = min(chunk, t0 + count - lo)
        sieve = np.zeros(length, dtype=np.bool_)
        for p, r in rules:
            sieve[(r - lo) % p::p] = True
        for t in np.flatnonzero(~sieve):
            yield a * (lo + int(t))


def verify(path):
    raw = path.read_bytes()
    w = json.loads(raw)
    primes = check_primes(w['prime_certificates'])
    assert list(independently_sieve(w)) == [row['n'] for row in w['survivors']]
    counts = Counter()
    best = None
    for row in w['survivors']:
        n, endpoint = row['n'], row['first_failure']
        assert isinstance(endpoint, int) and endpoint >= 1
        assert len(row['tests']) == endpoint
        for k, step in enumerate(row['tests'], start=1):
            powers = read_powers(step['factors'])
            assert step['k'] == k and set(powers) <= primes
            assert product(powers) == n-k
            tau = math.prod(e + 1 for e in powers.values())
            assert tau == step['tau'] and (tau > k + 2) == (k == endpoint)
        counts[endpoint] += 1
        if best is None or endpoint > best['first_failure']:
            best = row
    return {'input': path.name, 'document_sha256': hashlib.sha256(raw).hexdigest(),
            'multiplier': w['A'], 'start_t': w['start_t'],
            'end_t': w['start_t'] + w['count'] - 1, 'start_n': w['start_n'],
            'end_n': w['end_n'], 'endpoints': w['count'], 'survivors': sum(counts.values()),
            'prime_certificates': len(primes), 'failure_histogram': dict(sorted(counts.items())),
            'longest_passing_prefix_example': best, 'full_witnesses': 0}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('document', nargs='+', type=Path)
    args = parser.parse_args()
    print(json.dumps([verify(path) for path in args.document], indent=2))
