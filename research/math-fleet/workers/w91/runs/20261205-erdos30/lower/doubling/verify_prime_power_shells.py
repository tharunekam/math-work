"""Replay prime-power surplus counting in dyadic shells with two independent enumerations."""
import hashlib
import json
from math import isqrt
from pathlib import Path


def prime_sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            lo = p * p
            prime[lo::p] = bytes((limit - lo) // p + 1)
    return prime


def prime_power_by_division(n):
    if n < 2:
        return False
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True


def replay(max_exponent=15):
    end = 1 << (max_exponent + 1)
    primes = prime_sieve(end)
    powers = {}
    for p in range(2, end + 1):
        if primes[p]:
            n, e = p, 1
            while n <= end:
                assert n not in powers
                powers[n] = (p, e)
                n, e = n * p, e + 1
    trial = {n for n in range(2, end + 1) if prime_power_by_division(n)}
    assert trial == set(powers)
    results = []
    for exponent in range(1, max_exponent + 1):
        y = 1 << exponent
        odd = {n for n in powers if y < n < 2 * y and n % 2}
        starts = {m for m in range(y, 2 * y) if m in trial or m + 1 in trial}
        paired = {m for n in odd for m in (n - 1, n)}
        assert len(paired) == 2 * len(odd)
        assert starts == paired | {y, 2 * y - 1}
        results.append({
            "Y": y,
            "prime_count": sum(primes[n] for n in odd),
            "odd_prime_power_count": len(odd),
            "extra_composite_roots": sorted(n for n in odd if not primes[n]),
            "additional_endpoints": sorted(starts - paired),
            "guaranteed_distinct_drops": len(starts),
        })
    assert results[11]["guaranteed_distinct_drops"] == 947
    return {
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "tested_integers": end - 1,
        "shells": results,
    }


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
