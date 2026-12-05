"""Reconstruct and exhaustively verify the archived horizon-13 finite Sidon witness."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(creation):
    params = HERE / "H13.params"
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for name in ["replay", "verify"]:
            subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                            str(HERE / f"{name}.cpp"), "-o", str(tmp / name)], check=True)
        raw = tmp / "marks.txt"
        with raw.open("wb") as output:
            subprocess.run([tmp / "replay", params], stdout=output, check=True)
        a = list(map(int, raw.read_text().split()))
        if len(a) != 8193 or a != sorted(set(a)) or a[0] < 0:
            raise ValueError("Incorrect length, ordering, or minimum")
        if creation and a != list(map(int, creation.read_text().split())):
            raise ValueError("Reconstruction differs from original search")
        output = subprocess.check_output([tmp / "verify", raw], text=True)
        stats = {k:int(v) for k,v in (line.split("=") for line in output.splitlines())}
        if stats["positive_differences"] != 33558528 or stats["sums_including_doubles"] != 33566721:
            raise ValueError("The exhaustive check did not cover every pair")
        ratio = max(Fraction(a[1 << k], (k + 1)*4**k) for k in range(14))
        packet = {"coefficient_numerator":ratio.numerator, "coefficient_denominator":ratio.denominator,
                  "horizon":13, "marks":a}
        encoded = (json.dumps(packet, separators=(",",":")) + "\n").encode()
        jsonfile = HERE / "H13.json"
        if creation:
            jsonfile.write_bytes(encoded)
        elif jsonfile.read_bytes() != encoded:
            raise ValueError("Canonical witness bytes differ")
        dyadic = [{"level":k, "rank":1 << k, "mark":a[1 << k], "denominator":(k+1)*4**k,
                   "floor_cap":int(ratio * (k+1)*4**k)} for k in range(14)]
        evidence = {"horizon":13,"marks":len(a),"last_mark":a[-1],
                    "coefficient_numerator":ratio.numerator, "coefficient_denominator":ratio.denominator,
                    "attained_at":[k for k in range(14) if Fraction(a[1<<k],(k+1)*4**k)==ratio],
                    "exhaustive_verification":stats,"dyadic":dyadic,
                    "sha256":{f:digest(HERE/f) for f in ["H13.json","H13.params","oracle.hpp","replay.cpp","verify.cpp"]}}
        receipt = json.dumps(evidence, indent=2) + "\n"
        target = HERE / "H13-checks.json"
        if creation:
            target.write_text(receipt)
        elif target.read_text() != receipt:
            raise ValueError("Receipt differs")
        print(f"H13 verified at coefficient {ratio}, final mark {a[-1]:,}, SHA-256 {digest(jsonfile)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-from", type=Path,
                        help="Write the canonical packet after confirming this separate list")
    check(parser.parse_args().write_from)
