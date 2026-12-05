"""Validate the local 24-digit neighborhood certificate, optionally repeating every scan."""
import argparse
import hashlib
import json
import math
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
WIDE_SOURCE = HERE.parent / "repdigit-neighborhoods" / "wide-search.cpp"
STRIDE_SOURCE = HERE / "stride.cc"


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def witness(n):
    value = n * (n + 1) // 2
    digits = str(value)
    difference = int("".join(str(abs(int(a) - int(b))) for a, b in zip(digits, digits[1:])))
    root = math.isqrt(8 * difference + 1)
    require(root * root == 8 * difference + 1, f"Nontriangular transform at {n}")
    return [n, value, (root - 1) // 2, difference]


def rows(executable, low, high):
    result = subprocess.run([str(executable), str(low), str(high)], capture_output=True,
                            check=True, text=True)
    return [list(map(int, line.split())) for line in result.stdout.splitlines()]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true",
                        help="Repeat every original interval scan")
    parser.add_argument("--cross-check", action="store_true",
                        help="Repeat each interval with the other audited implementation")
    args = parser.parse_args()
    result = json.loads((HERE / "coverage.json").read_bytes())
    source_paths = {"wide": WIDE_SOURCE, "stride": STRIDE_SOURCE}
    for name, path in source_paths.items():
        require(hashlib.sha256(path.read_bytes()).hexdigest() == result["source_sha256"][name],
                f"Unexpected source contents for {name}")
    seen = []
    members = []
    total = 0
    earlier = json.loads((WIDE_SOURCE.parent / "coverage.json").read_bytes())
    old = [tuple(map(int, w["interval"])) for w in earlier["inclusive_disjoint_windows"]]
    with tempfile.TemporaryDirectory() as temporary:
        compiled = {}
        for name, path in source_paths.items():
            compiled[name] = Path(temporary) / name
            subprocess.run(["g++", "-O3", "-std=c++17", str(path), "-o", str(compiled[name])],
                           check=True)
            for n in (66935936095, 153373459223, 333098297181, 333395920254):
                require(rows(compiled[name], n - 7, n + 13) == [witness(n)],
                        f"High positive control failed for {name} at {n}")
        for entry in result["inclusive_disjoint_windows"]:
            low, high = map(int, entry["interval"])
            digit = entry["repdigit"]
            center = (math.isqrt(1 + 8 * digit * ((10 ** 24 - 1) // 9)) - 1) // 2
            require(int(entry["center"]) == center and low <= high and 1 <= digit <= 9,
                    "Invalid repdigit center or index bounds")
            require(10 ** 23 <= low * (low + 1) // 2 and high * (high + 1) // 2 < 10 ** 24,
                    "Interval leaves the 24-digit layer")
            require(all(high < a or b < low for a, b in old + seen),
                    "Interval overlaps a previous window")
            seen.append((low, high))
            total += high - low + 1
            exact = [list(map(int, row)) for row in entry["hits"]]
            indices = [row[0] for row in exact]
            require(indices == sorted(set(indices)) and all(low <= n <= high for n in indices)
                    and exact == [witness(n) for n in indices], "Invalid or duplicated witness")
            for n in indices:
                require(all(rows(exe, n, n) == [witness(n)] for exe in compiled.values()),
                        "The two implementations disagree on a reported member")
            source = entry["source"]
            require(source in compiled, "Unknown scanner")
            if args.replay:
                require(rows(compiled[source], low, high) == exact, "Source replay disagrees")
            if args.cross_check:
                other = "stride" if source == "wide" else "wide"
                require(rows(compiled[other], low, high) == exact, "Independent replay disagrees")
            members.extend(exact)
    require(total == int(result["tested_indices"]), "Incorrect total interval cardinality")
    require(len(members) == result["count"], "Incorrect aggregate witness count")
    print("Verified", total, "distinct 24-digit input indices and", len(members), "exact witnesses.")


if __name__ == "__main__":
    main()
