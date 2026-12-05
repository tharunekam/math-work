"""Run both audited C++ searches, check a direct control, and print all exact hits."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

SOURCE = Path("prior/research/math-fleet/workers/w109/runs/a087597")
WIDE_BLOB = "e850e738529529fe852b53b7cd1edf9939859caf"
INDEPENDENT_BLOB = "08d43e06a2f4035c4171f4b2cded3b249ee239bb"

def source(path, expected):
    raw = (SOURCE / path).read_bytes()
    header = f"blob {len(raw)}".encode() + bytes([0])
    if hashlib.sha1(header + raw).hexdigest() != expected:
        raise ValueError(f"Unexpected source for {path}")
    return raw.decode()

def witness(n):
    triangle = n * (n + 1) // 2
    digits = str(triangle)
    value = int("".join(str(abs(int(a)-int(b))) for a,b in zip(digits, digits[1:])) or "0")
    s = math.isqrt(8 * value + 1)
    if s * s == 8 * value + 1:
        return (n, triangle, (s - 1)//2, value)
    return None

def scan(executables, lo, hi):
    outputs = []
    for exe, stop in zip(executables, (hi, hi + 1)):
        result = subprocess.run([str(exe), str(lo), str(stop)], check=True,
                                text=True, stdout=subprocess.PIPE)
        outputs.append([tuple(map(int, line.split())) for line in result.stdout.splitlines()])
    full, pairs = outputs
    if [(n, j) for n, t, j, d in full] != pairs:
        raise ValueError("The independent searches disagree")
    ns = [row[0] for row in full]
    if ns != sorted(set(ns)) or any(n < lo or n > hi for n in ns):
        raise ValueError("Invalid witness index")
    if full != [witness(n) for n in ns]:
        raise ValueError("Direct arbitrary-precision decimal check failed")
    return full

def main():
    args = argparse.ArgumentParser()
    args.add_argument("lo", type=int)
    args.add_argument("hi", type=int)
    args.add_argument("receipt", type=Path)
    a = args.parse_args()
    if not 20000 <= a.lo <= a.hi <= 10**12:
        args.error("Expected an inclusive interval inside [20000, 10^12]")
    wide = source("extended-census/search_wide.cpp", WIDE_BLOB)
    independent = source("independent/enumerate36b.cc", INDEPENDENT_BLOB)
    old = "if(hi>36000000001ULL||lo>hi)"
    if independent.count(old) != 1:
        raise ValueError("Independent search range guard changed")
    independent = independent.replace(old, "if(hi>1000000000001ULL||lo>hi)")
    with tempfile.TemporaryDirectory() as work:
        builds = []
        for name, contents in [("wide", wide), ("independent", independent)]:
            cpp = Path(work) / (name + ".cc")
            exe = Path(work) / name
            cpp.write_text(contents)
            subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                            str(cpp), "-o", str(exe)], check=True)
            builds.append(exe)
        control = scan(builds, 20000, 300000)
        direct = [row for n in range(20000, 300001) if (row := witness(n)) is not None]
        if not control or control != direct:
            raise ValueError("Independent exhaustive decimal control failed")
        hits = scan(builds, a.lo, a.hi)
    result = {"inclusive_indices": [a.lo, a.hi], "tested_indices": a.hi-a.lo+1,
              "w109_source_git_blobs": [WIDE_BLOB, INDEPENDENT_BLOB],
              "small_control": {"inclusive_indices": [20000, 300000], "count": len(control)},
              "compiler": subprocess.check_output(["g++", "--version"], text=True).splitlines()[0],
              "columns": ["input_index", "input_triangle", "output_index", "difference"],
              "independently_verified_hits": hits}
    encoded = json.dumps(result, indent=2) + "\n"
    a.receipt.write_text(encoded)
    print(encoded, end="")

if __name__ == "__main__":
    main()
