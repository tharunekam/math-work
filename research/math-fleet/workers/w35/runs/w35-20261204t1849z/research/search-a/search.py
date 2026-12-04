#!/usr/bin/env python3
"""Exact bounded divisor search for the assigned Erdős 1052 H1 cases.

This is computational search evidence, not a Lean proof or checker receipt.
Every reported witness is independently rechecked by verify_witness().
"""
import argparse
import json
import time
from datetime import datetime, timezone
from pathlib import Path

QS = [7321, 7561, 7817, 7841]
ROOT = Path(__file__).resolve().parent


def now():
    return datetime.now(timezone.utc).isoformat()


def record(row):
    row = {"at_utc": now(), **row}
    with (ROOT / "search.jsonl").open("a") as f:
        f.write(json.dumps(row, sort_keys=True) + "\n")
    print(json.dumps(row, sort_keys=True), flush=True)


def verify_witness(q, r):
    checks = {
        "q_odd": q % 2 == 1,
        "divides_power_plus_one": (pow(2, 2 * q, r) + 1) % r == 0,
        "r_mod_3": r % 3 == 2,
        "r_mod_5": r % 5 != 0,
    }
    assert all(checks.values()), (q, r, checks)
    return checks


def search(q, start, stop):
    started = time.monotonic()
    residue = pow(4 * q, -1, 3)
    t0 = start + (residue - start) % 3
    tested = 0
    record({"event": "start", "q": q, "t_start": start, "t_stop": stop,
            "method": "r=4*q*t+1; t residue mod 3; skip multiples of 5"})
    for t in range(t0, stop + 1, 3):
        r = 4 * q * t + 1
        if r % 5 == 0:
            continue
        tested += 1
        if pow(2, 2 * q, r) == r - 1:
            result = {"q": q, "r": r, "t": t, "checks": verify_witness(q, r),
                      "t_start": start, "t_stop": stop, "tested": tested,
                      "seconds": time.monotonic() - started}
            (ROOT / f"witness-{q}.json").write_text(json.dumps(result, indent=2) + "\n")
            record({"event": "witness", **result})
            return result
    record({"event": "exhausted", "q": q, "t_start": start, "t_stop": stop,
            "tested": tested, "seconds": time.monotonic() - started})
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--stop", type=int, default=1_000_000)
    parser.add_argument("--q", type=int, nargs="+", choices=QS, default=QS)
    args = parser.parse_args()
    assert 1 <= args.start <= args.stop
    for q in args.q:
        witness_file = ROOT / f"witness-{q}.json"
        if witness_file.exists():
            witness = json.loads(witness_file.read_text())
            verify_witness(q, witness["r"])
            record({"event": "already_verified", "q": q, "r": witness["r"]})
            continue
        search(q, args.start, args.stop)


if __name__ == "__main__":
    main()
