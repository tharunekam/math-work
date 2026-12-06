"""Check the selected finite bounds using complete prime lists and direct residue buckets."""
from math import isqrt, prod
import json
from pathlib import Path
import sys


def check(rows):
    for row in rows:
        cutoff, z, height = (row[key] for key in ("cutoff", "wheel_cutoff", "index_length"))
        primes = [p for p in range(2, cutoff + 1) if all(p % q for q in range(2, isqrt(p) + 1))]
        tail = [p for p in primes if p > z]
        period = prod(p for p in primes if p <= z)
        if len(tail) != row["tail_primes"] or period != int(row["period"]):
            raise ValueError("the wheel or tail changed")
        total = 0
        for p in tail:
            buckets = [0] * p
            for i in range(height):
                buckets[i % p] += 1
            cap = max(buckets)
            if cap != (height - 1) // p + 1:
                raise ValueError("the worst residue does not match the quotient bound")
            total += cap
        if total != row["sum_of_capacities"] or total >= height or height * period != int(row["upper_exclusive"]):
            raise ValueError("the certificate cannot rule out a full cover")
        print(f"cutoff={cutoff} period={period} rows={height} charged={total} upper<{height * period}", flush=True)


if __name__ == "__main__":
    check(json.loads(Path(sys.argv[1]).read_bytes()))
