"""Independently count every uncovered residue with at most a 1 MiB bitmap."""
import hashlib
import json
import sys
from math import gcd, isqrt
from pathlib import Path


def verify(candidate, chunk_size=2**20):
    m = candidate["period"]
    low = [d for d in range(1, isqrt(m) + 1) if m % d == 0]
    moduli = sorted((set(low) | {m // d for d in low}) - {1})
    r = candidate["residues"]
    assert m % 2 and len(r) == len(moduli)
    assert all(0 <= a < d for a, d in zip(r, moduli))
    p = next(p for p in range(3, m + 3, 2)
             if gcd(p, m) == 1 and all(p % q for q in range(2, isqrt(p) + 1)))
    budget = (len(moduli)-1)//(p-2)
    holes, count, first_hole, digest = [], 0, None, hashlib.sha256()
    for start in range(0, m, chunk_size):
        bitmap = bytearray(min(chunk_size, m-start))
        size = len(bitmap)
        for d, a in zip(moduli, r):
            offset = (a-start) % d
            if offset < size:
                bitmap[offset::d] = bytes([1]) * (1 + (size-1-offset)//d)
        missed = bitmap.count(0)
        if missed:
            if first_hole is None:
                first_hole = start + bitmap.index(0)
            if count + missed <= budget:
                holes.extend(start+i for i in range(size) if bitmap[i] == 0)
        count += missed
        digest.update(bitmap)
    qualifies = 1 <= count <= budget
    return dict(period=m, divisors_excluding_one=len(moduli), fresh_prime=p,
                max_allowed=budget, exact_holes=count, first_hole=first_hole,
                qualifies=qualifies, witness_holes=holes if qualifies else None,
                coverage_bitmap_sha256=digest.hexdigest(), segment_size=chunk_size)


if __name__ == "__main__":
    print(json.dumps(verify(json.loads(Path(sys.argv[1]).read_text())), indent=2))
