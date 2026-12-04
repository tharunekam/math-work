#!/usr/bin/env python3
"""Sparse, reproducible diagnostics of a sufficient mass criterion.

This selects a few endpoints, not an exclusion interval. No root proof or
universal assertion follows. All tested integers are below 2**64; SymPy's
isprime uses a deterministic test in this range. GNU factor supplies explicit
factorizations, which are reconstructed and independently primality-checked.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import time

import sympy


WHEEL = 360360
ANCHORS = [10**6, 10**9, 10**12, 10**15, 10**18]


def factor_rows(n: int, window: int) -> list[dict]:
    values = [n - k for k in range(1, window + 1)]
    assert min(values) > 0 and max(values) < 2**64
    process = subprocess.run(
        ["factor", *map(str, values)], check=True, text=True,
        capture_output=True, timeout=120,
    )
    parsed = {}
    for line in process.stdout.splitlines():
        lhs, rhs = line.split(":", 1)
        value = int(lhs)
        primes = list(map(int, rhs.split()))
        product = 1
        for prime in primes:
            assert sympy.isprime(prime), (value, prime)
            product *= prime
        assert product == value
        powers = Counter(primes)
        tau = 1
        for exponent in powers.values():
            tau *= exponent + 1
        parsed[value] = {"factorization": sorted(powers.items()), "tau": tau}
    assert set(parsed) == set(values)
    total = 0
    rows = []
    for k, value in enumerate(values, 1):
        row = parsed[value]
        total += row["tau"]
        rows.append({"k": k, "m": value, **row, "mass": total,
                     "twice_mass_minus_budget": 2 * total - k * (k + 5),
                     "individual_excess": row["tau"] - (k + 2)})
    return rows


def choose_endpoints(per_anchor: int, attempts: int) -> tuple[list[dict], list[dict]]:
    selected = [{"n": 1420539120, "reason": "fixed earlier diagnostic endpoint",
                 "prime_cofactor_shifts": [1, 2, 3, 4]}]
    selection_log = []
    for anchor in ANCHORS:
        start = (anchor + WHEEL - 1) // WHEEL
        found = []
        for offset in range(attempts):
            n = WHEEL * (start + offset)
            assert n < 2**64
            if all(sympy.isprime(n // d - 1) for d in (1, 2, 3, 4)):
                found.append(n)
                selected.append({"n": n, "anchor": anchor,
                                 "offset_from_first_wheel_multiple": offset,
                                 "prime_cofactor_shifts": [1, 2, 3, 4]})
                if len(found) == per_anchor:
                    break
        selection_log.append({"anchor": anchor, "first_t": start,
                              "tested_t_count": offset + 1, "selected": found})
    return selected, selection_log


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--window", type=int, default=256)
    parser.add_argument("--per-anchor", type=int, default=3)
    parser.add_argument("--attempts", type=int, default=50000)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("mass_diagnostics.json"))
    args = parser.parse_args()
    begin = time.monotonic()
    selected, selection_log = choose_endpoints(args.per_anchor, args.attempts)
    results = []
    for item in selected:
        rows = factor_rows(item["n"], args.window)
        first_pointwise = next((row["k"] for row in rows if row["individual_excess"] > 0), None)
        first_mass = next((row["k"] for row in rows if row["twice_mass_minus_budget"] > 0), None)
        peak = max(rows, key=lambda row: row["twice_mass_minus_budget"])
        summary = {**item, "first_pointwise_failure": first_pointwise,
                   "first_mass_excess": first_mass,
                   "largest_mass_excess": {"k": peak["k"],
                                           "twice_mass_minus_budget": peak["twice_mass_minus_budget"]},
                   "window": args.window, "rows": rows}
        results.append(summary)
        print(json.dumps({key: value for key, value in summary.items() if key != "rows"}), flush=True)
    record = {
        "created_at": datetime.now(timezone.utc).isoformat(),
        "scope": "Sparse mass diagnostics only. No interval exclusion or full-root result.",
        "selection": "At each fixed anchor select the first few wheel multiples for which n/d-1 is prime for d=1,2,3,4, subject to an explicit search cap.",
        "wheel": WHEEL, "selection_log": selection_log,
        "sympy_version": sympy.__version__,
        "factor_version": subprocess.check_output(["factor", "--version"], text=True).splitlines()[0],
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "elapsed_seconds": time.monotonic() - begin,
        "results": results,
    }
    args.output.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"saved": str(args.output), "selected_count": len(results),
                      "elapsed_seconds": record["elapsed_seconds"]}), flush=True)


if __name__ == "__main__":
    main()
