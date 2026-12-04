"""Combine already established independent cover exclusions into a modulus bound."""
from pathlib import Path
from math import isqrt, prod
import json

def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def derive(budget, upper_excluded):
    k = budget + 1
    primes = []
    q = 3
    while len(primes) < k or primes[-1] <= upper_excluded:
        if is_prime(q): primes.append(q)
        q += 2
    last = max(primes[k-1], next(p for p in primes if p > upper_excluded))
    min_factors = primes[:k-1] + [last]
    return {"distinct_odd_primes_required": k, "one_prime_exceeds": upper_excluded,
            "smallest_possible_odd_radical_from_both_constraints": prod(min_factors),
            "minimizing_factors": min_factors}

root=Path(__file__).resolve().parent
rows=[json.loads(p.read_text()) for p in root.glob("*-wide.json") if p.stat().st_size]
accepted=[{v["budget"] for v in rows if v["parity"]==parity and not v["feasible"]}
          for parity in (0,1)]
budget=max(accepted[0].intersection(accepted[1]))
print(json.dumps(derive(budget, 293),indent=2))
