"""Enumerate odd equality indices r <= 10^30 under the large-witness wheel."""

from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve()
LIMIT = 10**30
PRIME_LIMIT = 100000
WHEEL = 360360
WHEEL_FACTORS = (8, 9, 5, 7, 11, 13)
NONRESIDUE_PRIMES = (3, 5, 11, 13)
WHEEL_THRESHOLD = 97368


def odd_primes(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound - p*p) // p + 1)
    return [p for p in range(3, bound + 1, 2) if flags[p]]


def run():
    if not PRIME_LIMIT**6 <= LIMIT < (PRIME_LIMIT + 1)**6:
        raise ValueError("invalid sixth-root cutoff")
    if prod(WHEEL_FACTORS) != WHEEL:
        raise ValueError("wheel")
    if any(any(x*x % q == 2 for x in range(q)) for q in NONRESIDUE_PRIMES):
        raise ValueError("invalid square obstruction")
    primes = odd_primes(PRIME_LIMIT)
    forbidden = prod(NONRESIDUE_PRIMES)
    rows = []
    by_support = Counter()
    above_threshold_by_support = Counter()
    first_failed_wheel_factor = Counter()
    small_endpoints = []
    wheel_hits = []

    def visit(first_prime_index, r, tau, support):
        n = r + tau - 2
        rows.append((r, tau, n))
        by_support[support] += 1
        if n > WHEEL_THRESHOLD:
            above_threshold_by_support[support] += 1
            for factor in WHEEL_FACTORS:
                if n % factor != 0:
                    first_failed_wheel_factor[factor] += 1
                    break
            else:
                wheel_hits.append((r, tau, n))
        else:
            small_endpoints.append((r, tau, n))
        for i in range(first_prime_index, len(primes)):
            p = primes[i]
            exponent = 6
            power = p**exponent
            if r * power > LIMIT:
                break
            while r * power <= LIMIT:
                if gcd(exponent + 1, forbidden) == 1:
                    visit(i+1, r*power, tau*(exponent+1), support+1)
                exponent += 2
                power *= p*p

    visit(0, 1, 1, 0)
    rows.sort()
    if len({r for r, _, _ in rows}) != len(rows):
        raise ValueError("duplicate enumeration")
    digest = sha256()
    for r, tau, n in rows:
        digest.update(f"{r},{tau},{n}\n".encode("ascii"))
    if sum(by_support.values()) != len(rows):
        raise ValueError("support accounting")
    if sum(first_failed_wheel_factor.values()) + len(wheel_hits) + len(small_endpoints) != len(rows):
        raise ValueError("wheel accounting")
    return {
        "source_sha256": sha256(HERE.read_bytes()).hexdigest(),
        "r_limit_inclusive": str(LIMIT), "odd_prime_limit_inclusive": PRIME_LIMIT,
        "number_of_odd_primes_in_range": len(primes),
        "nonresidue_primes": NONRESIDUE_PRIMES, "wheel": WHEEL,
        "necessary_wheel_applies_to_n_strictly_above": WHEEL_THRESHOLD,
        "enumerated_r_including_one": len(rows),
        "counts_by_number_of_prime_factors": dict(sorted(by_support.items())),
        "above_threshold_counts_by_number_of_prime_factors": dict(sorted(above_threshold_by_support.items())),
        "first_failed_wheel_factor_in_order": [[w, first_failed_wheel_factor[w]] for w in WHEEL_FACTORS],
        "derived_n_at_or_below_threshold": [list(x) for x in sorted(small_endpoints)],
        "large_wheel_compatible_triples": [list(x) for x in sorted(wheel_hits)],
        "sorted_triples_sha256_ascii_comma_LF": digest.hexdigest(),
        "largest_enumerated_r": str(rows[-1][0]),
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
