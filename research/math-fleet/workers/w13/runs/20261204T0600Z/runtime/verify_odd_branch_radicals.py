#!/usr/bin/env python3
"""Independently enumerate odd r <= 10^30 by the squarefree radical of r."""
import collections
import hashlib
import json
import math
from pathlib import Path

BOUND = 10**30
RADICAL_BOUND = 10**5
EXCLUDED = 3 * 5 * 11 * 13
WHEEL = (8, 9, 5, 7, 11, 13)
LARGE_ENDPOINT = 97368


def least_prime_factors(limit):
    least = list(range(limit + 1))
    for prime in range(2, math.isqrt(limit) + 1):
        if least[prime] == prime:
            for multiple in range(prime**2, limit + 1, prime):
                if least[multiple] == multiple:
                    least[multiple] = prime
    return least


def squarefree_primes(radical, least):
    primes = []
    while radical > 1:
        prime = least[radical]
        radical //= prime
        if radical % prime == 0:
            return None
        primes.append(prime)
    return primes


def lift_exponents(primes, value, index=0, divisor_count=1):
    if index == len(primes):
        yield value, divisor_count
        return
    step = primes[index] ** 2
    exponent = 6
    while value <= BOUND:
        if math.gcd(exponent + 1, EXCLUDED) == 1:
            yield from lift_exponents(primes, value, index+1, divisor_count*(exponent+1))
        exponent += 2
        value *= step


def verify():
    assert RADICAL_BOUND**6 == BOUND
    least = least_prime_factors(RADICAL_BOUND)
    records = []
    radical_count = 0
    for radical in range(1, RADICAL_BOUND+1, 2):
        primes = squarefree_primes(radical, least)
        if primes is None:
            continue
        radical_count += 1
        records.extend(lift_exponents(primes, radical**6))
    records.sort()
    assert all(a[0] < b[0] for a, b in zip(records, records[1:]))
    digest = hashlib.sha256()
    first_failure = collections.Counter()
    small = []
    survivors = []
    for value, count in records:
        endpoint = value + count - 2
        digest.update(f'{value},{count},{endpoint}\n'.encode('ascii'))
        if endpoint <= LARGE_ENDPOINT:
            small.append([value,count,endpoint])
            continue
        for factor in WHEEL:
            if endpoint % factor:
                first_failure[factor] += 1
                break
        else:
            survivors.append([value,count,endpoint])
    return dict(
        bound=BOUND, radical_bound=RADICAL_BOUND, excluded_tau_prime_product=EXCLUDED,
        radical_count=radical_count, candidate_count=len(records),
        stream_sha256=digest.hexdigest(), small=small, first_failure=first_failure,
        wheel_factors=WHEEL, large_endpoint_bound=LARGE_ENDPOINT, survivors=survivors,
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    )


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
