"""Verify every potentially coefficient-improving single suffix translation at H=11."""

import csv
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys


WITNESS_SHA = "5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd"
FIELDS = ["cut", "shift", "cross_left", "cross_right", "within_left", "within_right"]


def require(test, message):
    if not test:
        raise ValueError(message)


def verify(witness_path, certificate_path):
    data = witness_path.read_bytes()
    require(sha256(data).hexdigest() == WITNESS_SHA, "wrong H11 witness")
    marks = [int(line) for line in data.splitlines()]
    require(len(marks) == 2049 and marks[0] == 0, "wrong rank or origin")
    require(all(a < b for a, b in zip(marks, marks[1:])), "unordered ruler")

    # Recompute the Sidon property, including equal summands, from the witness.
    pair_count = len(marks) * (len(marks) + 1) // 2
    original_sums = {a + b for i, a in enumerate(marks) for b in marks[i:]}
    require(len(original_sums) == pair_count, "input already has a sum collision")
    del original_sums
    ratios = [Fraction(marks[2**k], (k + 1) * 4**k) for k in range(12)]
    first_scale = ratios.index(max(ratios))
    first_rank = 2**first_scale
    require(first_rank == 8 and max(ratios) == Fraction(149, 128), "wrong binding bound")

    # A cut is the first shifted index. Cut zero would destroy the fixed origin.
    # A cut above the first binding rank leaves its critical coefficient intact.
    eligible = {(t, s) for t in range(1, first_rank + 1)
                for s in range(1, marks[t] - marks[t - 1])}
    seen = set()
    with certificate_path.open(newline="", encoding="ascii") as stream:
        rows = csv.DictReader(stream)
        require(rows.fieldnames == FIELDS, "unexpected collision CSV columns")
        for row in rows:
            t, s, i, j, u, v = (int(row[key]) for key in FIELDS)
            require((t, s) in eligible and (t, s) not in seen, "duplicate or extraneous shift")
            require(0 <= i < t <= j < len(marks), "first pair does not cross the cut")
            require(0 <= u < v < len(marks) and (v < t or t <= u), "second pair crosses the cut")

            def revised(index):
                return marks[index] - (s if index >= t else 0)

            # Check the stock pair-sum definition directly on the translated marks.
            require(sorted((j, u)) != sorted((v, i)), "identical unordered index pairs")
            require(revised(j) + revised(u) == revised(v) + revised(i), "no sum collision")
            seen.add((t, s))
    require(seen == eligible and len(seen) == 290, "missing candidate shift")
    return {
        "witness_sha256": WITNESS_SHA,
        "certificate_sha256": sha256(certificate_path.read_bytes()).hexdigest(),
        "horizon": 11, "marks": len(marks), "distinct_unordered_sums": pair_count,
        "coefficient": str(max(ratios)), "first_binding_scale": first_scale,
        "first_binding_index": first_rank, "binding_mark": marks[first_rank],
        "all_bindings": [k for k in range(12) if ratios[k] == max(ratios)],
        "cut_range_inclusive": [1, first_rank],
        "legal_shifts_by_cut": [marks[t] - marks[t - 1] - 1 for t in range(1, first_rank + 1)],
        "candidate_shifts": len(eligible), "direct_collision_witnesses": len(seen),
        "safe_coefficient_improving_single_suffix_shifts": 0,
    }


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent
    paths = [Path(s) for s in sys.argv[1:]] or [folder / "h11.txt", folder / "h11-shortening.csv"]
    if len(paths) != 2:
        raise SystemExit("usage: h11-shortening-check.py [MARKS CERTIFICATE]")
    print(json.dumps(verify(*paths), indent=2))
