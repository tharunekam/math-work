"""Count the arithmetic candidates in the proved open interval 5 <= a < 523^2."""
from hashlib import sha256
from math import isqrt
import json

limit = 523**2
sieve = bytearray([1]) * limit
sieve[:2] = bytes(2)
for factor in range(2, isqrt(limit - 1) + 1):
    if sieve[factor]:
        start = factor * factor
        sieve[start::factor] = bytes((limit - 1 - start) // factor + 1)

large_primes = [p for p in range(523, limit, 6) if sieve[p]]
by_factor = {e: [e*p for p in large_primes if e*p < limit] for e in (1, 7, 13, 19)}
distinct = sorted({a for values in by_factor.values() for a in values})
assert sum(map(len, by_factor.values())) == len(distinct)
assert all(5 <= n < limit and n % 2 == 1 for n in distinct)
print(json.dumps({
    'lower_inclusive': 5,
    'upper_exclusive': limit,
    'possible_odd_exponents_before_factor_restrictions': len(range(5, limit, 2)),
    'remaining_candidates_by_small_factor': {e: len(xs) for e, xs in by_factor.items()},
    'remaining_distinct_candidates': len(distinct),
    'remaining_candidates_sha256_decimal_one_per_line': sha256(
        ''.join(f'{a}\n' for a in distinct).encode()).hexdigest(),
    'scope': 'Necessary prime factor shapes only. Further registered equations can exclude candidates.'
}, indent=2))
