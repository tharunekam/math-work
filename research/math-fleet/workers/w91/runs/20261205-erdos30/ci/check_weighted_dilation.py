"""Check the integer growth recurrence, boundary choice and published 2,046-mark seed."""
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
import re


def geometric_sum(base, steps):
    total = 0
    for _ in range(steps):
        total = base * total + 1
    return total


def exact_horizon(base, marks_side, surplus):
    for horizon in range(1, 64):
        size = base ** horizon * marks_side
        upper = isqrt(size - 1) + 1
        if upper + 1 < surplus + geometric_sum(base, horizon):
            return horizon, upper
    raise ValueError("no checked horizon")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ruler", type=Path)
    args = parser.parse_args()
    raw = args.ruler.read_bytes()
    marks = [int(x) for x in re.search(rb"private def marks : List .*? := \[([\d,\s]+)\]", raw, re.S)[1].split(b",")]
    assert len(marks) == 2046 and marks == sorted(set(marks)) and marks[0] == 1
    assert marks[-1] == 4118064 and marks[-1] <= 2030**2
    used = bytearray(marks[-1])
    count = 0
    for i, right in enumerate(marks):
        for left in marks[:i]:
            diff = right - left
            assert not used[diff]
            used[diff] = 1
            count += 1
    models = 0
    for b in range(2, 34):
        for a in range(0, 13):
            for m in sorted({1, b**a, max(1,b**a-1), 1 + b**a//2}):
                assert m <= b**a
                for s in (1,2,3,7,16,100):
                    top = m+s
                    for j in range(a+3):
                        assert top == b**j*m+s+geometric_sum(b,j)
                        if j < a+2:
                            nxt = b*top-(b-1)*s+1
                            assert nxt+(b-1)*s > b*top
                            top = nxt
                    z = b**(a+1)
                    assert b**(a+2)*m <= z*z and top > b**(a+2)*m+z+1
                    models += 1
    horizons = {b: exact_horizon(b,2030,16) for b in (2,3,5,7,11,2030)}
    assert horizons[2] == (11,2039) and horizons[3] == (9,6322)
    print(json.dumps({"ruler_lean_sha256": hashlib.sha256(raw).hexdigest(), "positive_differences": count,
                      "integer_models": models, "endpoint_horizons_and_ceiling_roots": horizons,
                      "formal_status":"ordinary arithmetic replay; pinned Lean result is separate"}, indent=2))


if __name__ == "__main__":
    main()
