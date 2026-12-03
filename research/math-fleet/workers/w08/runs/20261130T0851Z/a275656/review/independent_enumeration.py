#!/usr/bin/env python3
"""Independent inverse-residual certificate for the exact A275656 H1 range.

For each n and z, strip exact powers of four from n-z^2, then solve the
remaining two-square equation by integer square complements.  The author's
direct tuple generator is neither imported nor executed.
"""

import hashlib
import json
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 200
PINNED = {
    "REDUCTION.lean": (
        "aa728e0cac2aa08c9b96611a0c7d547af5e23df3eb12f0a6f02d8582508381c1",
        "09b71544e25514078575e140b5f17aac66acd2fd",
    ),
    "STATEMENT.lean": (
        "146728d0c0647478db5504c2edd53196700b90708fb706e6a86b6372b32fcc95",
        "442aa152831527e61c04486d538399adb43536d7",
    ),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def valid(n, witness):
    if len(witness) != 4 or not all(type(q) is int and q >= 0 for q in witness):
        return False
    k, x, y, z = witness
    scale = 1
    for _ in range(k):
        scale *= 4
    return x <= y <= z and scale * (1 + x * x + y * y) + z * z == n


def compute():
    sources = {}
    for name, (expected_sha, expected_blob) in PINNED.items():
        raw = (ROOT / "a275656_admission" / name).read_bytes()
        assert sha(raw) == expected_sha and blob(raw) == expected_blob
        sources[name] = {"bytes": len(raw), "sha256": sha(raw), "git_blob": blob(raw)}

    rows = []
    all_counts = []
    for n in range(1, LIMIT + 1):
        found = []
        # The positive first summand forces z^2 <= n-1, including z=0.
        for z in range(isqrt(n - 1), -1, -1):
            quotient = n - z * z
            k = 0
            while True:
                square_sum = quotient - 1
                for y in range(min(z, isqrt(square_sum)), -1, -1):
                    remainder = square_sum - y * y
                    x = isqrt(remainder)
                    if x <= y and x * x == remainder:
                        witness = (k, x, y, z)
                        assert valid(n, witness)
                        found.append(witness)
                if quotient % 4 != 0:
                    break
                quotient //= 4  # Exact division only, after the remainder check.
                k += 1
        assert found and len(found) == len(set(found))
        all_counts.append(len(found))
        rows.append([n, len(found), *found[0]])

    # This inequality analysis does not depend on the enumeration succeeding.
    assert 4 ** 4 > LIMIT and 15 * 15 > LIMIT
    assert all(0 <= r[2] <= 3 and 0 <= r[3] <= r[4] <= r[5] <= 14 for r in rows)
    return {
        "schema_version": 1,
        "target_id": "oeis-a275656.R1.H1",
        "method": "inverse n-z^2 residual; exact powers-of-four factorization; integer square-complement lookup",
        "n_range_inclusive": [1, LIMIT],
        "sources": sources,
        "complete_bounds": {"k": [0, 3], "ordered_variables": "0 <= x <= y <= z <= 14"},
        "row_columns": ["n", "representation_count", "k", "x", "y", "z"],
        "rows": rows,
        "missing_n": [],
        "minimum_representation_count": min(all_counts),
        "maximum_representation_count": max(all_counts),
        "n_zero_required": False,
        "prior_finite_verification_and_reduction_credit": "@dogaozden",
        "lean_run_performed": False,
        "novelty_claim": False,
        "parent_conjecture_closed": False,
    }


if __name__ == "__main__":
    result = compute()
    destination = Path(__file__).with_name("INDEPENDENT_ENUMERATION.json")
    destination.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({"status": "PASS_EXACT_INTEGER_ENUMERATION", "rows": len(result["rows"]),
                      "first": result["rows"][0], "last": result["rows"][-1],
                      "minimum_count": result["minimum_representation_count"],
                      "maximum_count": result["maximum_representation_count"],
                      "initial_thirteen_counts": [r[1] for r in result["rows"][:13]],
                      "output_sha256": sha(destination.read_bytes()), "lean_run_performed": False}, indent=2))
