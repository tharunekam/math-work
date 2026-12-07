"""Replay exact modular products with the GMP or FLINT native implementation."""
import argparse
from pathlib import Path
import hashlib
import json
import math
import subprocess
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

def fib_pair(n):
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c, d = a * (2 * b - a), a * a + b * b
        a, b = (c, d) if bit == "0" else (d, c + d)
    return a, b

def period_divisor(t):
    if t % 2:
        return 2 if t % 3 == 0 else 1
    a, b = fib_pair(t // 2)
    return 2 * b - a if t // 2 % 2 else a

def residual(t, known):
    value = period_divisor(t)
    for q in [2, 3, 7]:
        if t % q == 0:
            lower = period_divisor(t // q)
            while (g := math.gcd(value, lower)) > 1:
                value //= g
    for p in map(int, known):
        assert value % p == 0
        while value % p == 0:
            value //= p
    return value

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--flint", action="store_true")
    parser.add_argument("--first-only", action="store_true")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    def read(name):
        return json.loads((here / name).read_text())
    first = read("seven-progression-products-22.json")
    second = [] if args.first_only else read("seven-additional-products.json")
    metadata = {r["T"]: r for r in read("seven-native-cofactors.json")}
    for row in first + second:
        t = row["T"]
        if "cofactor" in row:
            r = row["cofactor"]
        else:
            meta = metadata[t]
            r = str(residual(t, meta["recognized"]))
            assert hashlib.sha256(r.encode()).hexdigest() == meta["remaining_sha256"]
        cmd = [str(args.executable.resolve()), str(t // 2), str(row["multiplier"]), r]
        if args.flint:
            cmd.append("2048")
        run = subprocess.run(cmd, check=True, capture_output=True, text=True)
        actual = [line for line in run.stdout.splitlines() if line.startswith("progression ")]
        expected = ["progression {sign} {count} {cutoff} {remainder} {gcd}".format(**p)
                    for p in row["progressions"]]
        assert actual == expected, t
        fingerprint = hashlib.sha256(("\n".join(actual) + "\n").encode()).hexdigest()
        print(t, fingerprint, flush=True)

if __name__ == "__main__":
    main()
