"""Replay paired prime-power starting indices with a sieve on sixteen dyadic shells."""
import json
from math import isqrt

limit = 2**17
primes = bytearray([1]) * (limit + 1)
primes[:2] = bytes([0, 0])
for p in range(2, isqrt(limit) + 1):
    if primes[p]:
        for k in range(p * p, limit + 1, p):
            primes[k] = 0
powers = set()
for p in range(3, limit + 1, 2):
    if primes[p]:
        q = p
        while q <= limit:
            powers.add(q)
            q *= p
shells = []
for exponent in range(1, 17):
    Y = 2**exponent
    roots = sorted(q for q in powers if Y < q < 2*Y)
    starts = {s for q in roots for s in [q-1, q]}
    assert len(starts) == 2*len(roots)
    assert all(Y <= s < 2*Y for s in starts)
    extra = sorted({Y, 2*Y-1} - starts)
    shells.append(dict(Y=Y, odd_prime_powers=len(roots), primes=sum(primes[Y+1:2*Y]),
                       paired_starts=len(starts), additional_endpoint_starts=extra,
                       total_starts=len(starts)+len(extra), witness_exclusive_upper=4*Y**2))
assert shells[3]["paired_starts"] == 14
assert shells[11]["paired_starts"] == 946 and shells[11]["total_starts"] == 947
print(json.dumps({"scope":"distinct arithmetic starts using both certified Bose bounds at prime powers",
                  "shells":shells}, indent=2))
