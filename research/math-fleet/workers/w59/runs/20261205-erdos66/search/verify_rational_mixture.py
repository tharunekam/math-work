"""Replay an exact convex combination of finite Erdős 66 row-count vectors."""

import argparse
import hashlib
import json
import math
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positions(values, horizon):
    require(isinstance(values, list), "expected an array of positions")
    require(all(type(x) is int and 0 <= x < horizon for x in values),
            "position outside the horizon")
    require(values == sorted(set(values)), "positions must be strictly increasing")
    return set(values)


def envelope(n):
    level = (n + 1).bit_length() - 1
    radius = 2 * (1 + math.isqrt(level - 1))
    return 2 * level - radius, 2 * level + radius


def ordered_counts(points, horizon):
    result = [0] * horizon
    support = sorted(points)
    for i, a in enumerate(support):
        for j in range(i, len(support)):
            n = a + support[j]
            if n >= horizon:
                break
            result[n] += 1 if i == j else 2
    return result


def replay(reference_path, mixture_path):
    reference_bytes = reference_path.read_bytes()
    reference = json.loads(reference_bytes)
    data = json.loads(mixture_path.read_bytes())
    require(data["schema"] == 1 and
            data["kind"] == "convex-combination-of-ordered-sum-rows" and
            data["target"] == "e66-log2-v1", "unrecognized mixture")
    digest = hashlib.sha256(reference_bytes).hexdigest()
    require(digest == data["reference"]["sha256"], "reference SHA-256 mismatch")
    require(reference["schema"] == 1 and reference["target"] == data["target"],
            "unrecognized reference")
    first = data["first_row"]
    horizon = data["horizon"]
    require(type(first) is int and first == 64 and type(horizon) is int and horizon > first,
            "invalid row interval")
    reference_horizon = reference["horizon"]
    require(type(reference_horizon) is int and first <= reference_horizon <= horizon,
            "invalid reference horizon")
    base = positions(reference["elements"], reference_horizon)
    for n, count in enumerate(ordered_counts(base, reference_horizon)):
        if n >= first:
            lower, upper = envelope(n)
            require(lower <= count <= upper, f"reference fails at row {n}")

    denominator = data["denominator"]
    require(type(denominator) is int and denominator > 0, "invalid denominator")
    weighted = [0] * horizon
    membership = [0] * horizon
    weights = []
    failures = []
    for member in data["members"]:
        weight = member["weight"]
        require(type(weight) is int and weight > 0, "invalid weight")
        removed = positions(member["remove"], horizon)
        added = positions(member["add"], horizon)
        require(removed <= base and added.isdisjoint(base), "invalid donor difference")
        support = (base - removed) | added
        for x in support:
            membership[x] += weight
        invalid = []
        for n, count in enumerate(ordered_counts(support, horizon)):
            weighted[n] += weight * count
            if n >= first:
                lower, upper = envelope(n)
                if count < lower or count > upper:
                    invalid.append(n)
        weights.append(weight)
        failures.append(invalid)
    require(sum(weights) == denominator, "weights do not sum to the denominator")
    fractional = [j for j, p in enumerate(membership) if 0 < p < denominator]
    require(len(fractional) == data["fractional_coordinates"] and fractional and
            fractional[0] == data["first_variable_coordinate"], "fractional support mismatch")
    require(2 * fractional[0] >= horizon, "two variable coordinates can meet in a checked row")

    # Squaring the rational membership polynomial is a separate computation.
    # A square coefficient has at most one contribution per occupied first
    # coordinate, and each contribution is at most denominator squared.
    occupied = [(j, p) for j, p in enumerate(membership) if p]
    width = (len(occupied) * denominator**2).bit_length()
    packed = sum(p << (width * j) for j, p in occupied)
    square = packed * packed
    mask = (1 << width) - 1
    lower_tight = []
    upper_tight = []
    for n, numerator in enumerate(weighted):
        require((square & mask) == denominator * numerator,
                f"membership square disagrees at row {n}")
        square >>= width
        if n >= first:
            lower, upper = envelope(n)
            require(denominator * lower <= numerator <= denominator * upper,
                    f"convex row numerator outside bounds at {n}")
            if numerator == denominator * lower:
                lower_tight.append(n)
            if numerator == denominator * upper:
                upper_tight.append(n)
    return {
        "kind": data["kind"],
        "data_sha256": hashlib.sha256(mixture_path.read_bytes()).hexdigest(),
        "reference_sha256": digest,
        "rows_verified": horizon - first,
        "weights": weights,
        "denominator": denominator,
        "first_variable_coordinate": fractional[0],
        "fractional_coordinates": len(fractional),
        "lower_tight_rows": len(lower_tight),
        "upper_tight_rows": len(upper_tight),
        "individual_violations": failures,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("mixture", type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(args.reference, args.mixture), sort_keys=True))
