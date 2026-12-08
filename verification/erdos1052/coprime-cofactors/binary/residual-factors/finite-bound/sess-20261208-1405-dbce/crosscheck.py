"""Check every entry of the committed Lean tables against an independent prime enumeration."""
from collections import Counter
from math import isqrt
from pathlib import Path
import json
import re

text = Path("lemmas/BinaryLeastPrimeCertificates.lean").read_text()
data = json.loads(Path("verification/erdos1052/coprime-cofactors/binary/least-primes.json").read_text())
factors = [int(n) for n in re.search(r"private def factors : Array ℕ := #\[([\d, ]+)\]", text).group(1).split(",")]
forbidden = [int(n) for n in re.search(r"def forbidden : List ℕ :=\s*\[([\d, ]+)\]", text).group(1).split(",")]
assert len(factors) == 512 and data["limit"] == 4096
primes = []
for k, d in enumerate(factors):
    p = 8 * k + 1
    prime = p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))
    if prime:
        primes.append(p)
    if prime or p == 1:
        assert d == 0
    else:
        assert 2 <= d < p and p % d == 0
ordinary = [r["p"] for r in data["rows"]]
assert ordinary == forbidden == [p for p in primes if p not in (2657, 3761)]
assert [p for p in primes if p not in ordinary] == [2657, 3761]
sizes = Counter(len(r["paths"]) for r in data["rows"])
assert len(primes) == 133 and sizes == {1: 79, 2: 52}
print(json.dumps({"progression": [1, 4089], "progression_values": len(factors),
                  "proper_composite_divisors": len(factors) - len(primes) - 1,
                  "primes": len(primes), "first_prime": primes[0], "last_prime": primes[-1],
                  "single_path_cases": sizes[1], "paired_path_cases": sizes[2],
                  "exceptional_primes": [2657, 3761]}))
