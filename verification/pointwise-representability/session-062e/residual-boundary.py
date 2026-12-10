"""Exact boundary check for the finite-prime residual test; no Lean verdict."""
from math import isqrt
import json

def least_factor(n):
    assert n >= 2
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), n)

def square_pairs(n):
    for x in range(isqrt(n)+1):
        y = isqrt(n-x*x)
        if x*x+y*y == n:
            yield x, y

P = 9239
rows = [p for p in range(7, P+1, 4) if least_factor(p) == p]
assert len(rows) == 575
interval = [(q, least_factor(q)) for q in range(P+4, 9312, 4)]
p, q = [n for n, f in interval if n == f]
assert (p, q) == (9283, 9311)
r = p*q
n = r+9**2+25**0
assert r == 86434013 and n == 86434095
assert r % 4 == 1 and r % 3 == 2
assert all(r % t != 0 for t in rows)
assert r % (p*p) != 0 and r % (q*q) != 0
assert n % 4 == 3 and n % 3 == 0
assert not list(square_pairs(r))
x, y = next(square_pairs(n-2))
assert n == 1+1+x*x+y*y
print(json.dumps(dict(
    cutoff=P, number_of_inert_primes_tested_excluding_3=len(rows),
    progression_and_least_factor=interval,
    first_two_untested_inert_primes=[p, q],
    smallest_non_norm_passing_mod4_mod3_and_all_table_tests=r,
    square_pair_candidates_checked=isqrt(r)+1,
    b=2, d=0, first_coefficient=1, second_coefficient=1,
    input=n, alternate_representation=dict(a=0, b=0, c=0, d=0, x=x, y=y),
    limitation="A failure of this offset, not a counterexample to A(n). Minimality uses the separate companion-prime argument."
), indent=2))
