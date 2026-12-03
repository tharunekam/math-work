#!/usr/bin/env python3
"""Independent exact polynomial-convolution check of A267861 H1, n=1..1000.

No Lean execution or candidate-generator imports.  Complete bounded factors are
convolved with integer coefficients; one certificate is reconstructed backwards.
"""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 1000
PINNED = {
    "REDUCTION.lean": (
        "adb12553185ecc5a58c04a81c7f602fe802589abeadcee2b06c54a3cbc855552",
        "4d38beda0ec0541fc844319e9b2cdffd5c7787d3",
    ),
    "STATEMENT.lean": (
        "71297fc6f9a05474367b0df8655c3b45745ed1d62a65aacbb6fa1d07c6a6893c",
        "538ae6dfd9aeca1d9673fa40b5088e7de5a2a5b8",
    ),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def fourth(q):
    # Repeated multiplication is used here, independently of Lean's ^ notation.
    square = q * q
    return square * square


def value(witness):
    t, u, v, w, x, y, z = witness
    return (t + t + fourth(u) + fourth(v) + 2 * fourth(w)
            + 3 * fourth(x) + 4 * fourth(y) + 6 * fourth(z))


def valid(n, witness):
    return (len(witness) == 7
            and all(type(q) is int and q >= 0 for q in witness)
            and witness[0] <= 1 and witness[1] <= witness[2]
            and witness[2] > 0 and value(witness) == n)


def compute():
    sources = {}
    for name, (expected_sha, expected_blob) in PINNED.items():
        raw = (ROOT / "a267861_reconciliation" / name).read_bytes()
        assert sha(raw) == expected_sha and blob(raw) == expected_blob
        sources[name] = {"sha256": sha(raw), "git_blob": blob(raw), "bytes": len(raw)}

    # Bounds follow from nonnegativity and the positive coefficient of each
    # fourth power.  Each next excluded value already exceeds LIMIT alone.
    assert fourth(6) > LIMIT
    assert 2 * fourth(5) > LIMIT and 3 * fourth(5) > LIMIT
    assert 4 * fourth(4) > LIMIT and 6 * fourth(4) > LIMIT

    factors = [
        [(2 * t, (t,)) for t in range(2)],
        [(fourth(u) + fourth(v), (u, v))
         for v in range(1, 6) for u in range(v + 1)],
        [(2 * fourth(w), (w,)) for w in range(5)],
        [(3 * fourth(x), (x,)) for x in range(5)],
        [(4 * fourth(y), (y,)) for y in range(4)],
        [(6 * fourth(z), (z,)) for z in range(4)],
    ]

    # histories[j][n] counts representations of n using the first j factors.
    # Repeated exponents, if any, are retained with their correct multiplicity.
    histories = [[1] + [0] * LIMIT]
    for factor in factors:
        previous = histories[-1]
        current = [0] * (LIMIT + 1)
        for exponent, _ in factor:
            for n in range(exponent, LIMIT + 1):
                current[n] += previous[n - exponent]
        histories.append(current)

    counts = histories[-1]
    assert counts[0] == 0  # v > 0 makes every represented integer positive.
    assert all(c > 0 for c in counts[1:])
    rows = []
    for n in range(1, LIMIT + 1):
        remainder = n
        parts = [None] * len(factors)
        for j in range(len(factors) - 1, -1, -1):
            for exponent, values in sorted(factors[j], reverse=True):
                if exponent <= remainder and histories[j][remainder - exponent]:
                    parts[j] = values
                    remainder -= exponent
                    break
            assert parts[j] is not None
        assert remainder == 0
        witness = tuple(q for part in parts for q in part)
        assert valid(n, witness)
        rows.append([n, counts[n], *witness])

    result = {
        "schema_version": 1,
        "target_id": "oeis-a267861.R1.H1",
        "method": "exact truncated generating-polynomial convolution and reverse-factor certificate reconstruction",
        "n_range_inclusive": [1, LIMIT],
        "source_files": sources,
        "complete_bounds": {"t": [0, 1], "v": [1, 5], "u": "0 <= u <= v", "w": [0, 4], "x": [0, 4], "y": [0, 3], "z": [0, 3]},
        "factor_term_counts": [len(f) for f in factors],
        "row_columns": ["n", "representation_count", "t", "u", "v", "w", "x", "y", "z"],
        "rows": rows,
        "missing_n": [],
        "minimum_representation_count": min(counts[1:]),
        "maximum_representation_count": max(counts[1:]),
        "n_zero_representation_count": counts[0],
        "lean_run_performed": False,
        "novelty_claim": False,
        "parent_conjecture_closed": False,
        "credits": {"statement": "@Interne52105110", "prior_finite_verification_and_reduction": "@prathameshnium"},
    }
    return result


if __name__ == "__main__":
    result = compute()
    destination = Path(__file__).with_name("INDEPENDENT_ENUMERATION.json")
    destination.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({"status": "PASS_EXACT_INTEGER_ENUMERATION", "target_id": result["target_id"],
                      "rows": len(result["rows"]), "first": result["rows"][0], "last": result["rows"][-1],
                      "minimum_count": result["minimum_representation_count"],
                      "maximum_count": result["maximum_representation_count"],
                      "output_sha256": sha(destination.read_bytes()), "lean_run_performed": False}, indent=2))
