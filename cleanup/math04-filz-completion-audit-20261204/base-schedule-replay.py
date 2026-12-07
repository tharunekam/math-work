#!/usr/bin/env python3
"""Replay the entire finite cyclic-schedule table using exact Python integers.

This checks finite data, not a Lean elaboration or the arbitrary-order theorem.
Run from the repository root:
  python filz-canonical-audit/base-schedule-replay.py
"""

import ast
import hashlib
import itertools
import json
import math
import re
import sys
from datetime import datetime, timezone
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROOF = HERE / "proof.lean"
EXPECTED_SOURCE_SHA256 = "563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d"


def require(test, message):
    if not test:
        raise ValueError(message)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def parse_one(pattern, source):
    found = re.findall(pattern, source, re.DOTALL)
    require(len(found) == 1, "Expected one literal: " + pattern)
    return ast.literal_eval(found[0].replace("#[", "["))


def endpoints(n, pm, index):
    free = n - 2 * len(pm)
    require(free >= 0, "Natural subtraction must not truncate")
    if index < free:
        return index + 1, index + 1
    path = index - free
    require(0 <= path < len(pm), "Boundary index out of range")
    return n - 2 * path, n - (2 * pm[path] + 1)


def main():
    started = datetime.now(timezone.utc).isoformat()
    proof_bytes = PROOF.read_bytes()
    source_sha = hashlib.sha256(proof_bytes).hexdigest()
    require(source_sha == EXPECTED_SOURCE_SHA256, "Pinned proof digest mismatch")
    source = proof_bytes.decode("utf-8")
    choices = parse_one(r"def choices : Array \(List ℕ\) := (#\[[^\n]+\])", source)
    table = parse_one(
        r"def cyclicTable : Array \(Array ℕ\) := (#\[.*?\])\s*\n\ndef baseSchedule",
        source,
    )
    require(len(table) == 28, "Need all 28 rows")
    require(len(choices) == 10, "Need all ten endpoint permutations")
    expected_choices = {p for k in range(4) for p in itertools.permutations(range(k))}
    require({tuple(p) for p in choices} == expected_choices, "Incomplete permutation census")
    require(all(len(r) == 10 for r in table), "Incorrect table width")
    checked, skipped = [], []
    prime_edge_checks = 0
    actual_circles = []
    for row, values in enumerate(table):
        n = 2 * (row + 1)
        for col, (pm, packed) in enumerate(zip(choices, values)):
            k = len(pm)
            if 2 * k > n or (n == 6 and k == 3):
                skipped.append({"n": n, "permutation": pm,
                                "reason": "space" if 2*k > n else "excluded boundary (6,3)"})
                continue
            require(isinstance(packed, int) and packed >= 0, "Invalid packed natural")
            remaining = packed
            schedule = []
            for _ in range(n - k):
                digit = remaining % 128
                schedule.append((digit // 2, bool(digit % 2)))
                remaining //= 128
            require(remaining == 0, "Unexpected discarded high digits")
            require(sorted(i for i, _ in schedule) == list(range(n-k)),
                    f"Component permutation failed at {(n, col)}")
            oriented = []
            for index, reverse in schedule:
                ends = endpoints(n, pm, index)
                oriented.append(tuple(reversed(ends)) if reverse else ends)
            require(len(oriented) > 0, "An actual closing edge requires a nonempty schedule")
            sums = [oriented[i][1] + oriented[(i+1) % len(oriented)][0]
                    for i in range(len(oriented))]
            require(all(is_prime(s) for s in sums), f"A prime join failed at {(n, col)}")
            prime_edge_checks += len(sums)
            checked.append({"n": n, "k": k, "permutation": pm,
                            "schedule": schedule, "cyclic_join_sums": sums,
                            "packed_zero": packed == 0})
            if k == 0:
                labels = [a for a, b in oriented]
                require(all(a == b for a, b in oriented), "Free labels must be singletons")
                require(sorted(labels) == list(range(1, n+1)), "Circle label mismatch")
                actual_circles.append({"n": n, "labels": labels, "cyclic_prime_sums": sums})
    require(len(checked) == 260 and len(skipped) == 20, "Admissibility count mismatch")
    zero_cases = [(c["n"], c["k"], c["permutation"]) for c in checked if c["packed_zero"]]
    require(zero_cases == [(2, 1, [0])], "Unexpected admissible zero schedule")
    evidence = {"scope": "All finite schedule-table data, including closing edges",
                "source_sha256": source_sha, "checked": checked, "skipped": skipped,
                "actual_circles_k_zero": actual_circles}
    evidence_bytes = (json.dumps(evidence, indent=2) + "\n").encode()
    (HERE / "base-schedule-replay-evidence.json").write_bytes(evidence_bytes)
    receipt = {
        "status": "passed",
        "started_at_utc": started,
        "completed_at_utc": datetime.now(timezone.utc).isoformat(),
        "command": "python filz-canonical-audit/base-schedule-replay.py",
        "python": sys.version.split()[0],
        "source_sha256": source_sha,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "evidence_sha256": hashlib.sha256(evidence_bytes).hexdigest(),
        "rows": len(table), "columns": len(choices), "admissible_schedules": len(checked),
        "excluded_cells": len(skipped), "cyclic_prime_join_checks": prime_edge_checks,
        "actual_circle_orders": [x["n"] for x in actual_circles],
        "primality_method": "Deterministic trial division through integer square root",
        "admissible_zero_schedule": {"n": 2, "k": 1, "permutation": [0]},
        "new_lean_run": False, "official_checker_receipt": False,
        "limits": ["Virtual-path interiors are hypotheses of Boundary and are not this finite-data test.",
                   "This replay does not elaborate the Lean source or prove the infinite induction."]}
    (HERE / "base-schedule-replay-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
