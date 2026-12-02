#!/usr/bin/env python3
"""Run disjoint private search bands above the source's verification bound.

Fermat-passing numbers only reject search candidates; they are never labelled
proven prime. A negative run gives no universal mathematical conclusion.
"""
import hashlib
import argparse
import json
import math
from pathlib import Path
import subprocess
import time

from pell_cover import assess
from prepare_scan import prepare_records

ROOT = Path(__file__).resolve().parent
PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]


def prepare(records, lower, upper, target):
    scan_input, _ = prepare_records(records, lower, upper)
    target.write_text(scan_input)


def main():
    assert __debug__
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--positive-indices", action="store_true")
    args = parser.parse_args()
    previous = 50_000_000_000_000
    for index, upper in enumerate([10**14, 10**15, 10**16, 10**17, 10**18, 2**64 - 1]):
        lower = previous + 1
        previous = upper
        moduli = []
        modulus = 2
        for p in PRIMES:
            if modulus * p > (upper - lower) // 2500:
                break
            moduli.append(p)
            modulus *= p
        started = time.monotonic()
        records = [assess(upper, parity, moduli, 3000, 6426501 + 100 * index + parity, 512, args.positive_indices) for parity in (0, 1)]
        prefix = ROOT / f"{'positive-' if args.positive_indices else ''}band-{index}"
        prefix.with_suffix(".filters.json").write_text(json.dumps(records, separators=(",", ":")) + "\n")
        scan_input = prefix.with_suffix(".txt")
        prepare(records, lower, upper, scan_input)
        with scan_input.open() as source:
            output = subprocess.run([str(ROOT / "scan_filters")], stdin=source,
                                    text=True, stdout=subprocess.PIPE, check=True).stdout
        result = json.loads(output)
        result.update({"lower": str(lower), "upper": str(upper), "modulus": str(modulus),
                       "indices_lower_bound": 1 if args.positive_indices else 0,
                       "best_unfiltered_shift_counts": [r["patterns"][0]["unfiltered_shift_count"] for r in records],
                       "filter_and_scan_seconds": time.monotonic() - started,
                       "input_sha256": hashlib.sha256(scan_input.read_bytes()).hexdigest(),
                       "public_claim_confirmed": False})
        prefix.with_suffix(".result.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result), flush=True)
        if int(result["candidate_n"]) != 0:
            break


if __name__ == "__main__":
    main()
