"""Combine the archived distinct-prime and largest-prime lower bounds."""
from itertools import count
from math import isqrt, prod
import json


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


primes = (n for n in count(3, 2) if is_prime(n))
first = [next(primes) for _ in range(24)]
largest = next(q for q in primes if q > 2000)
bound = prod(first) * largest
assert largest == 2003
assert bound == 2309026315891436702390231800552753704105
print(json.dumps({
    "distinct_odd_prime_bound_from_prior_work": 25,
    "least_24_odd_primes": first,
    "product_24": prod(first),
    "first_prime_above_bound": largest,
    "progression_step_minimum": bound,
    "matched_worker_state": True,
}, indent=2))
