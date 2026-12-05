"""Check aggregate prefix density bounds and exact one-row continuation capacities."""
import argparse
from bisect import bisect_right
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


def interval(n):
    k = (n + 1).bit_length() - 1
    radius = 2 * (1 + isqrt(k - 1))
    return 2 * k - radius, 2 * k + radius


def audit(source, folder):
    raw = source.read_bytes()
    data = json.loads(raw)
    h, points = data["horizon"], data["elements"]
    assert data["target"] == "e66-log2-v1" and data["schema"] == 1 and h >= 64
    assert all(type(a) is int and 0 <= a < h for a in points) and points == sorted(set(points))
    counts = [0] * (2 * h)
    for a in points:
        for b in points:
            counts[a + b] += 1
    lower, upper = [], []
    for n in range(2 * h):
        lo, hi = interval(n) if n >= 64 else (counts[n], counts[n])
        lower.append(lo)
        upper.append(hi)
        if 64 <= n < h and not lo <= counts[n] <= hi:
            raise ValueError(f"{source}: invalid source at {n}")

    # Every pair of elements <=t sums to <=2t. All representations of rows
    # <=t have both summands <=t. Counts of unconstrained rows below 64
    # are fixed in the supplied prefix.
    lo_sum, hi_sum = [], []
    sl = su = 0
    for l, u in zip(lower, upper):
        sl += l
        su += u
        lo_sum.append(sl)
        hi_sum.append(su)
    density_violations = []
    for t in range(h):
        size = bisect_right(points, t)
        if not lo_sum[t] <= size * size <= hi_sum[2*t]:
            density_violations.append(t)
    bad = []
    for n in range(h, 2*h):
        minimum = counts[n]
        maximum = minimum + 2 * bisect_right(points, n-h)
        # The diagonal is already determined because n<2h. Varying the
        # tail creates independent *pairs*, so the attainable counts have
        # the parity of minimum and step 2, including both endpoints.
        feasible_low = max(lower[n], minimum)
        feasible_low += (feasible_low - minimum) % 2
        if feasible_low > min(upper[n], maximum):
            bad.append([n, minimum, maximum, lower[n], upper[n]])
    return {"file": str(source.relative_to(folder)), "sha256": sha256(raw).hexdigest(),
            "exclusive_horizon": h, "points": len(points), "density_violations": density_violations,
            "first_frozen_failure_n_min_max_lower_upper": bad[0] if bad else None,
            "number_of_frozen_failing_rows_before_double_horizon": len(bad)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("search_directory", type=Path)
    parser.add_argument("--replay", type=Path, help="Recheck the exact files named by a saved audit")
    args = parser.parse_args()
    folder = args.search_directory
    expected = json.loads(args.replay.read_text()) if args.replay else None
    if expected is None:
        sources = sorted(path for group in ["certificates", "intermediate", "families", "bank"]
                         for path in (folder / group).rglob("*.json"))
    else:
        sources = []
        for record in expected["records"]:
            name = Path(record["file"])
            if name.is_absolute() or ".." in name.parts:
                raise ValueError("Expected a relative certificate path")
            sources.append(folder / name)
    records = [audit(path, folder) for path in sources]
    result = {"files": len(records), "distinct_sha256": len({r["sha256"] for r in records}),
                      "row_failures": sum(bool(r["number_of_frozen_failing_rows_before_double_horizon"])
                                          for r in records),
                      "with_density_violations": sum(bool(r["density_violations"]) for r in records),
                      "records": records}
    if expected is not None and expected != result:
        raise ValueError("Recomputed audit differs from its archived record")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
