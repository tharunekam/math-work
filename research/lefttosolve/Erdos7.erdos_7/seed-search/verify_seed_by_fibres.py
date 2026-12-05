"""Check every residue of a proposed hole-repair seed, partitioning by prime-power fibres."""

import json
import sys
from math import gcd, isqrt
from pathlib import Path


def divisors_over_one(period):
    factors = set()
    for d in range(1, isqrt(period) + 1):
        if period % d == 0:
            factors.update((d, period // d))
    return sorted(factors - {1})


def check(candidate, fibre_step, block_size=1 << 19):
    period = candidate["period"]
    if fibre_step <= 0 or period % fibre_step:
        raise ValueError("the fibre step must divide the period")
    divisors = divisors_over_one(period)
    residues = candidate["residues"]
    if len(residues) != len(divisors):
        raise ValueError("one residue per nonunit divisor is required")
    for residue, divisor in zip(residues, divisors):
        if not 0 <= residue < divisor:
            raise ValueError("residue outside canonical range")

    projected = [[] for _ in range(fibre_step)]
    for modulus, residue in zip(divisors, residues):
        common = gcd(fibre_step, modulus)
        reduced = modulus // common
        for fibre in range(residue % common, fibre_step, common):
            if reduced == 1:
                projected[fibre].append((1, 0))
                continue
            inverse = pow(fibre_step // common, -1, reduced)
            target = ((residue - fibre) // common * inverse) % reduced
            projected[fibre].append((reduced, target))

    length = period // fibre_step
    misses = []
    first_hole = None
    for fibre, rows in enumerate(projected):
        if (1, 0) in rows:
            misses.append(0)
            continue
        count = 0
        for start in range(0, length, block_size):
            size = min(block_size, length - start)
            covered = bytearray(size)
            for modulus, residue in rows:
                offset = (residue - start) % modulus
                if offset < size:
                    hits = 1 + (size - 1 - offset) // modulus
                    covered[offset::modulus] = b"\x01" * hits
            count += covered.count(0)
            local_first = covered.find(0)
            if local_first >= 0:
                witness = fibre + fibre_step * (start + local_first)
                first_hole = witness if first_hole is None else min(first_hole, witness)
        misses.append(count)

    holes = sum(misses)
    fresh = next(p for p in range(3, period + 3, 2)
                 if period % p and all(p % d for d in range(2, isqrt(p) + 1)))
    return {"period": period, "fibre_step": fibre_step, "holes_by_fibre": misses,
            "exact_holes": holes, "first_hole": first_hole, "fresh_prime": fresh,
            "nonunit_divisors": len(divisors),
            "max_allowed_holes": (len(divisors) - 1) // (fresh - 2),
            "qualifies": holes > 0 and (fresh - 2) * holes < len(divisors)}


if __name__ == "__main__":
    proposal = json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(check(proposal, int(sys.argv[2])), sort_keys=True))
