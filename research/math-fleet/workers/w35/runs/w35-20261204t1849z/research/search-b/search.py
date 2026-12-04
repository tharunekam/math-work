#!/usr/bin/env python3
"""Exact modular divisor-certificate search for the assigned four q values.

Only integer arithmetic is used.  A reported witness r satisfies
    pow(2, 2*q, r) == r - 1, r % 3 == 2, r % 5 != 0.
The progression r = 4*q*t + 1 is a search restriction, not a claim of
completeness for arbitrary composite divisors.  A failed finite search is
not a mathematical nonexistence certificate.
"""

import argparse
import datetime
import json
from pathlib import Path
import platform
import time


QS = (7873, 8513, 8761, 9433)
HERE = Path(__file__).resolve().parent


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def log(event):
    event = {"utc": stamp(), **event}
    line = json.dumps(event, sort_keys=True)
    print(line, flush=True)
    with (HERE / "search.jsonl").open("a", encoding="utf-8") as handle:
        handle.write(line + "\n")


def record_witness(q, t, r):
    # Independently recompute the requested congruence before recording.
    residue = pow(2, 2 * q, r)
    assert r == 4 * q * t + 1
    assert residue == r - 1 and r % 3 == 2 and r % 5 != 0
    witness = {
        "q": q, "t": t, "r": r, "exponent": 2 * q,
        "pow_residue": residue, "r_mod_3": r % 3, "r_mod_5": r % 5,
        "verified_utc": stamp(),
    }
    path = HERE / ("witness-" + str(q) + ".json")
    path.write_text(json.dumps(witness, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    log({"event": "witness", **witness})


def search(q, start, stop):
    started = time.monotonic()
    tested = 0
    # Because 4 == 1 (mod 3), q*t == 1 (mod 3) is equivalent
    # to r == 2 (mod 3).  q is not divisible by 3 for these inputs.
    first = start + ((pow(q, -1, 3) - start) % 3)
    log({"event": "start", "q": q, "start_t": start, "stop_t": stop,
         "first_t": first, "stride_t": 3, "python": platform.python_version()})
    for t in range(first, stop + 1, 3):
        r = 4 * q * t + 1
        if r % 5 == 0:
            continue
        tested += 1
        if pow(2, 2 * q, r) == r - 1:
            record_witness(q, t, r)
            log({"event": "finish", "q": q, "status": "found", "tested": tested,
                 "last_t": t, "elapsed_seconds": time.monotonic() - started})
            return True
        if tested % 1000000 == 0:
            log({"event": "checkpoint", "q": q, "tested": tested, "last_t": t,
                 "elapsed_seconds": time.monotonic() - started})
    log({"event": "finish", "q": q, "status": "no_witness_in_range", "tested": tested,
         "start_t": start, "stop_t": stop, "elapsed_seconds": time.monotonic() - started})
    return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--stop", type=int, default=1000000)
    parser.add_argument("--q", type=int, nargs="*", default=list(QS))
    args = parser.parse_args()
    assert 1 <= args.start <= args.stop
    assert all(q in QS for q in args.q)
    for q in args.q:
        if (HERE / ("witness-" + str(q) + ".json")).exists():
            log({"event": "skip_existing_witness", "q": q})
            continue
        search(q, args.start, args.stop)


if __name__ == "__main__":
    main()
