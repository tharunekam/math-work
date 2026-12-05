"""Replay a half-integral membership witness by two independent integer counts."""

import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path


def check(donor_path, point_path, *, original_core=True):
    raw = donor_path.read_bytes()
    donor = json.loads(raw)
    spec = json.loads(point_path.read_bytes())
    if hashlib.sha256(raw).hexdigest() != spec["reference_sha256"]:
        raise ValueError("donor digest mismatch")
    if donor["horizon"] != 4382 or donor["target"] != "e66-log2-v1":
        raise ValueError("wrong reference")
    if (spec["kind"], spec["target"], spec["denominator"], spec["first_row"],
            spec["horizon"]) != ("half-integral-membership", "e66-log2-v1", 2, 64, 4383):
        raise ValueError("unrecognized relaxation")
    horizon = spec["horizon"]

    def coordinates(values):
        if any(type(j) is not int or not 0 <= j < horizon for j in values):
            raise ValueError("invalid position")
        if sorted(set(values)) != values:
            raise ValueError("positions must be sorted and unique")
        return set(values)

    base = coordinates(donor["elements"])
    remove = coordinates(spec["remove_full"])
    add = coordinates(spec["add_full"])
    half = coordinates(spec["half"])
    if not remove <= base or add & base:
        raise ValueError("invalid full-coordinate edits")
    full = (base - remove) | add
    if full & half:
        raise ValueError("overlapping half and full coordinates")
    coefficients = [2 * (j in full) + (j in half) for j in range(horizon)]
    # Four times the ordered rational row sum is the integer square coefficient.
    width = (4 * horizon).bit_length()
    word = sum(c << (width * j) for j, c in enumerate(coefficients))
    word *= word
    mask = (1 << width) - 1
    support = sorted(full | half)
    on_lower = on_upper = 0
    for n in range(64, horizon):
        count = sum(coefficients[i] * coefficients[n - i] for i in support if i <= n)
        if count != ((word >> (width * n)) & mask):
            raise ValueError(f"packing and direct sum disagree at {n}")
        k = (n + 1).bit_length() - 1
        slack = isqrt(k - 1) + 1
        lo, hi = 8 * (k - slack), 8 * (k + slack)
        if not lo <= count <= hi:
            raise ValueError(f"row {n} outside scaled interval: {count} vs [{lo}, {hi}]")
        on_lower += count == lo
        on_upper += count == hi
    if original_core:
        # Each clause is checked from the recomputed sparse coefficients.
        core = {3843: (14, {3821, 3834}), 4056: (30, {3834}),
                4115: (16, {3834, 3877}), 4193: (32, {3821, 3877})}
        for n, (value, positions) in core.items():
            active = {j for j in half if n >= j and n - j in full}
            if active != positions or ((word >> (width * n)) & mask) != 4 * value:
                raise ValueError(f"rounding obstruction mismatches row {n}")
    if half and 2 * min(half) < horizon:
        raise ValueError("nonlinear pair of half coordinates may contribute")
    return dict(kind=spec["kind"], first_row=64, last_row=horizon - 1,
                rows=horizon - 64, denominator=2, full_coordinates=len(full),
                half_coordinates=len(half), tight_lower=on_lower, tight_upper=on_upper)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("donor", type=Path)
    parser.add_argument("point", type=Path)
    parser.add_argument("--rows-only", action="store_true",
                        help="verify a different point without the original nine-half core")
    args = parser.parse_args()
    print(json.dumps(check(args.donor, args.point, original_core=not args.rows_only), sort_keys=True))
