"""Independent enumeration of all residue classes and Fermat comparisons."""
import json
from itertools import product
from math import gcd, prod
from pathlib import Path

root = Path(__file__).resolve().parent
inputs = json.loads((root / "proper-parts.json").read_text())
rows = json.loads((root / "quartic-classes.json").read_text())
for original, row in zip(inputs, rows, strict=True):
    d = original["d"]
    factors = [int(q) for q, e in original["factors"] if e == 1]
    A = int(original["A"])
    assert d == row["d"] and prod(factors) == A and len(set(factors)) == 4
    D = prod(p ** ((e + 3) // 4) for p, e in original["orderFactors"])
    roots = sorted(map(int, row["residues"]))
    period = 6 * A * D
    # Necessity: k^4=-1 mod each of four distinct known primes, so there
    # are at most 4^4 roots modulo A. There are just two units modulo 6.
    assert gcd(6 * D, A) == gcd(6, D) == 1
    assert len(roots) == len(set(roots)) == 2 * 4**4
    assert roots[0] > 0 and roots[-1] < period and int(row["period"]) == period
    assert all(k % D == 0 and gcd(k, 6) == 1 and pow(k, 4, A) == A-1 for k in roots)
    # Independently check B | 3^d-1 for exact candidate modulus. Python's
    # fixed-dividend remainder and JavaScript's repeated modular powers are different.
    count = 0
    hits = []
    # An exact 3^94021-1 has about 149,020 binary digits. Use modular
    # exponentiation there, and a single precomputed dividend for d=1519.
    dividend = 3**d-1 if d == 1519 else None
    for t, r in product(range(row["blocks"]), roots):
        k = t * period + r
        N = k**4 + 1
        is_hit = dividend % N == 0 if dividend is not None else pow(3, d, N) == 1
        count += 1
        if is_hit:
            hits.append(str(k))
    assert hits == row["success"] == [] and count == row["checked"]
    assert row["nextCandidate"] == str(row["blocks"] * period + roots[0])
    print(d, count, row["nextCandidate"])
