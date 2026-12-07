"""Verify the ordered representation bounds in a finite wider-band certificate."""

import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path


def bounds(n, coefficient):
    target = (n + 1).bit_length() - 1
    squared = coefficient * coefficient * target
    root = isqrt(squared)
    width = root + (root * root < squared) + 4
    return target - width, target + width


def verify(path):
    raw = path.read_bytes()
    certificate = json.loads(raw)
    summands = certificate["summands"]
    horizon = certificate["horizon"]
    if type(horizon) is not int or horizon < 0:
        raise ValueError("The horizon must be a nonnegative integer.")
    if any(type(a) is not int or not 0 <= a <= horizon for a in summands):
        raise ValueError("A summand is outside the integer prefix.")
    if summands != sorted(set(summands)):
        raise ValueError("The summands must be strictly increasing.")
    if certificate["pointwise_band"] != "|r(n)-t| <= ceil(sqrt(4*t)) + 4, t=floor(log2(n+1))":
        raise ValueError("Unrecognized target band.")
    counts = [0] * (horizon + 4)
    for a in summands:
        for b in summands:
            if a + b >= len(counts):
                break
            counts[a + b] += 1
    lower_tight = upper_tight = retired_failures = 0
    for n, actual in enumerate(counts[:horizon + 1]):
        lower, upper = bounds(n, 2)
        if not lower <= actual <= upper:
            raise ValueError(f"At {n}, count {actual} lies outside [{lower}, {upper}].")
        lower_tight += (actual == lower)
        upper_tight += (actual == upper)
        lower_old, upper_old = bounds(n, 1)
        retired_failures += not lower_old <= actual <= upper_old
    n = horizon + 1
    lower, upper = bounds(n, 2)
    forced = None
    if horizon == 65632 and {0, 1, 2}.issubset(summands):
        transition = [counts[n+j] for j in range(3)]
        after = [value + 2 for value in transition]
        if transition != [2, 18, 28] or after != [4, 20, 30]:
            raise ValueError("Unexpected transition for the archived frozen prefix.")
        forced = {"addition": n, "before": transition, "after": after,
                  "last_feasible_frozen_horizon": horizon + 2}
    return {"horizon": horizon, "frozen_prefix": forced, "summands": len(summands), "checked_targets": horizon + 1,
            "lower_tight": lower_tight, "upper_tight": upper_tight,
            "retired_band_failures": retired_failures, "last_count": counts[horizon],
            "next_zero_extension": {"n": n, "count": counts[n], "lower": lower, "upper": upper},
            "certificate_sha256": hashlib.sha256(raw).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?",
                        default=Path(__file__).with_name("wider-band-65632.json"))
    print(json.dumps(verify(parser.parse_args().certificate), indent=2))
