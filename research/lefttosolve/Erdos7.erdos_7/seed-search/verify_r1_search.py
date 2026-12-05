"""Read a candidate JSON from r1_period_search.cpp and mark a whole period afresh."""
import hashlib
import json
import sys
from math import gcd, isqrt
from pathlib import Path


def check(path):
    result = json.loads(Path(path).read_text())
    period = result["period"]
    small = [d for d in range(1, isqrt(period) + 1) if period % d == 0]
    divisors = sorted((set(small) | {period // d for d in small}) - {1})
    p = next(p for p in range(3, period + 3, 2)
             if gcd(p, period) == 1 and all(p % q for q in range(2, isqrt(p) + 1)))
    residues = result["residues"]
    assert len(residues) == len(divisors) and period % 2
    covered = bytearray(period)
    for modulus, residue in zip(divisors, residues):
        assert 0 <= residue < modulus
        covered[residue::modulus] = bytes([1]) * (period // modulus)
    holes = covered.count(0)
    assert holes == result["incremental_holes"]
    digest = hashlib.sha256(covered).hexdigest()
    print(f"period={period} divisors_excluding_one={len(divisors)} fresh_prime={p}")
    print(f"exact_holes={holes} max_allowed={(len(divisors)-1)//(p-2)} "
          f"first_hole={covered.find(0)} qualifies={0 < holes and (p-2)*holes < len(divisors)}")
    print(f"coverage_bitmap_sha256={digest}")


if __name__ == "__main__":
    for name in sys.argv[1:]:
        check(name)
