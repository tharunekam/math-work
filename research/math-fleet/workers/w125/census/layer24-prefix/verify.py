"""Verify the uninterrupted beginning of the 24-digit input layer using all three archives."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GROWTH = HERE.parent.parent / "growth"
FIRST = (math.isqrt(8 * (10**23 - 1) + 1) - 1) // 2 + 1


LAST = (math.isqrt(8 * (10**24 - 1) + 1) - 1) // 2


def get(path):
    return json.loads(path.read_bytes())


def validate():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true", help="Repeat each new 24-digit input scan")
    args = parser.parse_args()
    result = get(HERE / "coverage.json")
    previous = []
    for directory in ("repdigit-neighborhoods", "neighborhoods24"):
        for row in get(GROWTH / directory / "coverage.json")["inclusive_disjoint_windows"]:
            lo, hi = map(int, row["interval"])
            previous.append((lo, hi, row["hits"]))
    current = []
    source = GROWTH / "neighborhoods24" / "stride.cc"
    if hashlib.sha256(source.read_bytes()).hexdigest() != result["source_sha256"]:
        raise ValueError("The strided enumerator source changed")
    with tempfile.TemporaryDirectory() as scratch:
        exe = Path(scratch) / "enumerator"
        if args.replay:
            subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
        for row in result["new_intervals"]:
            lo, hi = map(int, row["inclusive_indices"])
            vals = [tuple(map(int, hit)) for hit in row["hits"]]
            if not FIRST <= lo <= hi <= LAST or row["count"] != len(vals):
                raise ValueError("Invalid archived input interval")
            for end in (lo, hi):
                word = str(end * (end + 1) // 2)
                if "input_decimal_prefix" in row and not word.startswith(row["input_decimal_prefix"]):
                    raise ValueError("Input prefix does not match the assigned interval")
                if "input_prefix_interval" in row:
                    left, right = row["input_prefix_interval"]
                    if not left <= word[:len(left)] <= right:
                        raise ValueError("Input prefix interval does not match the endpoints")
            for a, b, _ in previous + current:
                if lo <= b and a <= hi:
                    raise ValueError("Repeated input index in the new scan")
            for n, x, j, d in vals:
                word = str(x)
                digits = int("".join(str(abs(int(a) - int(b))) for a, b in zip(word, word[1:])))
                if not (lo <= n <= hi and n * (n + 1) // 2 == x and j * (j + 1) // 2 == d == digits):
                    raise ValueError("An exact witness did not verify")
            if args.replay:
                out = subprocess.check_output([str(exe), str(lo), str(hi)], text=True)
                observed = [tuple(map(int, s.split())) for s in out.splitlines()]
                if observed != vals:
                    raise ValueError(f"Full replay disagrees at {lo}")
            current.append((lo, hi, row["hits"]))

    live = FIRST
    all_hits = []
    for lo, hi, hits in sorted(previous + current):
        if hi < FIRST:
            continue
        if lo > live:
            break
        live = max(live, hi + 1)
        all_hits.extend(tuple(map(int, hit)) for hit in hits if FIRST <= int(hit[0]) < live)
    all_hits.sort()
    new_size = sum(hi - lo + 1 for lo, hi, _ in current)
    if not (result["first_input_index"] == FIRST and result["last_contiguous_input_index"] == live - 1
            and result["complete_prefix_indices"] == live - FIRST and result["new_indices"] == new_size
            and [list(map(str, hit)) for hit in all_hits] == result["hits_in_complete_prefix"]):
        raise ValueError("The uninterrupted prefix or its witness table did not reproduce")
    print("Exact coverage", FIRST, "through", live - 1, "inclusive, with", len(all_hits), "members")
    print("Distinct new indices:", new_size)


if __name__ == "__main__":
    validate()
