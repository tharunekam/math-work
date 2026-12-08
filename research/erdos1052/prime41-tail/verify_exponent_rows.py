"""Replay every listed obstruction using exact integer arithmetic and trial division."""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

file = Path(__file__).with_name("exponent_rows.json")
rows = json.loads(file.read_text())
core = {2, 3, 5, 7, 13, 41, 127, 163, 1303, 3301, 3361, 8191}

@cache
def prime(n):
    return n >= 2 and all(n % k != 0 for k in range(2, isqrt(n) + 1))

divisors = []
lengths = Counter()
nodes = set()
for d, chain in rows:
    assert d >= 3 and d % 2 == 1 and chain
    assert all(d % x for x in divisors)
    assert all(prime(p) and p not in (2, 41) for p in chain)
    assert pow(4, d, chain[0]) == chain[0] - 1
    assert all((q + 1) % p == 0 for q, p in zip(chain, chain[1:]))
    assert chain[-1] <= 18128 and chain[-1] not in core
    lengths[len(chain)] += 1
    divisors.append(d)
    nodes.update(chain)

def ruled_out(p):
    return p in (3, 5, 7) or p % 8 in (5, 7) or p in divisors

first = next(p for p in range(3, 30001, 2) if prime(p) and not ruled_out(p))
assert first == 131
print(json.dumps({
    "session":"sess-20261208-1548-a6cb",
    "data_sha256":sha256(file.read_bytes()).hexdigest(),
    "distinct_obstructions":len(divisors),
    "distinct_prime_witnesses":len(nodes),
    "chain_lengths":dict(sorted(lengths.items())),
    "first_odd_prime_not_excluded_by_these_certificates_and_mod8":first,
    "native_integer_checks":"exact modular exponentiation, trial division up to the integer square root for every distinct prime, successor divisibility at each edge, and final support cutoff",
    "status":"passed",
},indent=2))
