"""Independently replay the Ruzsa decoder and compare all exceptional gaps to the core."""

from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re


def audit(folder):
    source = (folder / "h11.txt").read_bytes()
    if sha256(source).hexdigest() != "5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd":
        raise ValueError("Unexpected mark list")
    marks = list(map(int, source.split()))
    table = (folder / "H11CrossData.lean").read_text()
    raw = re.search(r"def exceptional : Array Nat := #\[([0-9,]+)\]", table)
    if raw is None:
        raise ValueError("Exceptional coordinates missing")
    exc = set(map(int, raw[1].split(",")))
    core = [a for a in marks if a not in exc]
    if len(exc) != 61 or len(core) != 1988 or not exc <= set(marks):
        raise ValueError("Unexpected core partition")

    p = 2011
    phase = [pow(35, k, p) for k in range(p - 1)]
    decode = {}
    for a in core:
        u = phase[a % (p - 1)]
        if a % p != (1248 * u + 690) % p or u in decode:
            raise ValueError("Core phase is ambiguous or off the affine graph")
        decode[u] = a
    core_gaps = bytearray((marks[-1] >> 3) + 1)
    for a, b in combinations(core, 2):
        z = b - a
        if z <= 0 or core_gaps[z >> 3] & (1 << (z & 7)):
            raise ValueError("Invalid or duplicate core gap")
        core_gaps[z >> 3] |= 1 << (z & 7)

    missing_lower, missing_upper, other_gap = 0, 0, 0
    for a, b in combinations(marks, 2):
        if a not in exc and b not in exc:
            continue
        z = b - a
        if core_gaps[z >> 3] & (1 << (z & 7)):
            raise ValueError("Exceptional gap also belongs to a core pair")
        q = phase[z % (p - 1)]
        alpha = 0 if q == 1 else z * pow(1248 * (q - 1), -1, p) % p
        lo, hi = decode.get(alpha), decode.get(alpha * q % p)
        if lo is None:
            missing_lower += 1
        elif hi is None:
            missing_upper += 1
        elif hi != lo + z:
            other_gap += 1
        else:
            raise ValueError("Decoder contradicts direct enumeration")
    return {
        "marks_sha256": sha256(source).hexdigest(),
        "core_points": len(core),
        "exceptional_points": len(exc),
        "distinct_core_differences": len(core) * (len(core) - 1) // 2,
        "exceptional_pairs_checked": missing_lower + missing_upper + other_gap,
        "no_decoded_lower": missing_lower,
        "lower_present_upper_absent": missing_upper,
        "decoded_gap_differs": other_gap,
        "cross_collisions": 0,
    }


if __name__ == "__main__":
    print(json.dumps(audit(Path(__file__).resolve().parent), indent=2))
