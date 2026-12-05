#!/usr/bin/env python3
"""Verify all m-mark Sidon certificates for 8 <= m <= 8192 at width (m-2)^2."""
import csv
import hashlib
import json
import subprocess
import sys
from pathlib import Path


SMALL = {
    8: [1, 8, 11, 17, 19, 31, 32, 36],
    14: [1, 5, 7, 21, 36, 53, 60, 78, 79, 87, 90, 100, 123, 128],
}


def require(test, message):
    if not test:
        raise ValueError(message)


def main():
    if len(sys.argv) != 4:
        raise SystemExit("usage: verify_interval_gain.py independent-binary field-rows crop-csv")
    binary, fields, crops = sys.argv[1:]
    replay = subprocess.run([binary, fields, crops], capture_output=True, text=True, check=True)
    require(not replay.stderr, "unexpected independent replay diagnostics")
    receipt = json.loads(replay.stdout)
    sizes = set()
    for m, marks in SMALL.items():
        sums = [a+b for i, a in enumerate(marks) for b in marks[i:]]
        require(len(marks) == m and marks == sorted(set(marks)), "invalid small ruler")
        require(marks[0] >= 1 and marks[-1] <= (m-2)**2, "small ruler outside its interval")
        require(len(set(sums)) == m*(m+1)//2, "small ruler fails pair-sum check")
        sizes.add(m)
    nfield = 0
    with open(crops, newline="") as stream:
        for row in csv.DictReader(stream):
            m, width = int(row["m"]), int(row["width"])
            require(8 <= m <= 8192 and m not in sizes, "repeated or out-of-range size")
            require(0 < width <= (m-2)**2, "crop exceeds strong interval bound")
            sizes.add(m)
            nfield += 1
    require(sizes == set(range(8,8193)), "missing size for the asserted full interval")
    require(nfield == receipt["positive_rows"], "field-row count mismatch")
    top = 8191**2-1
    result = {"first_m":8, "last_m":8192, "distinct_sizes":len(sizes),
              "direct_integer_rulers":SMALL, "field_replay":receipt,
              "crop_sha256":hashlib.sha256(Path(crops).read_bytes()).hexdigest(),
              "first_N":36, "last_N":top, "number_of_N":top-36+1,
              "conclusion":"h(N) >= floor(sqrt(N)) + 2 throughout the stated interval"}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
