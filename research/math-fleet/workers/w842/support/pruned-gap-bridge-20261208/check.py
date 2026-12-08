"""Verify a target range with the triangular-interval theorem and the native gap checkers."""
import json
import subprocess
import sys
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory


def triangular(k):
    return k*(k-1)//2


def covered_by_interval(m):
    """First order k with m < T(k), then the integer endpoint in PR 564."""
    k = (1+isqrt(8*m+1))//2+1
    if not triangular(k-1) <= m < triangular(k):
        raise ArithmeticError("incorrect triangular order")
    return k >= 74 and (k % 2 == 0 or k % 3 == 0 or
                        m <= triangular(k+1)-2*(3*k//4)+1)


def segments(lower, upper):
    start = lower
    symbolic = covered_by_interval(lower)
    for m in range(lower+1, upper+1):
        current = covered_by_interval(m)
        if current != symbolic:
            yield start, m-1, symbolic
            start, symbolic = m, current
    yield start, upper, symbolic


def check(lower, upper, width, scanner, verifier):
    if not 64880 <= lower <= upper < 1049418 or width < 1800:
        raise ValueError("range outside the ratio-100 verifier")
    scanner, verifier = Path(scanner).resolve(), Path(verifier).resolve()
    result = {"lower": lower, "upper": upper, "width": width, "symbolic_targets": 0,
              "scanned_targets": 0, "runs": []}
    with TemporaryDirectory() as isolated:
        csv = Path(isolated)/"gaps.csv"
        for lo, hi, symbolic in segments(lower, upper):
            extent = hi-lo+1
            if symbolic:
                result["symbolic_targets"] += extent
                continue
            args = [str(hi), str(lo), str(width)]
            with csv.open("wb") as output:
                subprocess.run([str(scanner), *args], stdout=output, check=True)
            got = subprocess.run([sys.executable, "-I", str(verifier), str(csv), *args],
                                 capture_output=True, text=True, check=True)
            receipt = json.loads(got.stdout)
            if (receipt["lower"], receipt["upper"], receipt["width"]) != (lo, hi, width):
                raise ValueError("scan receipt endpoints disagree")
            result["runs"].append(receipt)
            result["scanned_targets"] += extent
    if result["symbolic_targets"]+result["scanned_targets"] != upper-lower+1:
        raise ValueError("incomplete target range")
    return result


if __name__ == "__main__":
    print(json.dumps(check(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]),
                           sys.argv[4], sys.argv[5]), sort_keys=True))
