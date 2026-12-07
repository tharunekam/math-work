"""Certify the rank-16 cap obstruction for the retained 2,000-mark repair at x=202."""

import argparse
import csv
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
WITNESS_HASH = "5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd"
DELETION_HASH = "a4cd04dbb8b8e8ef506a544abc69c940cabf90b31b153501137eacbb98b35627"
CAP = 1490
COLUMNS = ["candidate", "new_partner", "old_left", "old_right"]


def checked_marks():
    original = (ROOT / "h11.txt").read_bytes()
    deleted = (ROOT / "h11-insertion-delete.txt").read_bytes()
    if sha256(original).hexdigest() != WITNESS_HASH or sha256(deleted).hexdigest() != DELETION_HASH:
        raise ValueError("Incorrect source hashes")
    a, d = set(map(int, original.split())), set(map(int, deleted.split()))
    if len(a) != 2049 or len(d) != 50 or not d <= a or 202 in a:
        raise ValueError("Incorrect source or deletion list")
    return sorted((a - d) | {202})


def write_certificate(marks, path):
    used = bytearray(2 * marks[-1] // 8 + 1)
    for a, b in combinations_with_replacement(marks, 2):
        index, bit = divmod(a + b, 8)
        if used[index] & (1 << bit):
            raise ValueError("Repaired source is not Sidon")
        used[index] |= 1 << bit

    new_pairs = {}
    for x in sorted(set(range(CAP + 1)) - set(marks)):
        for y in [x, *marks]:
            index, bit = divmod(x + y, 8)
            if used[index] & (1 << bit):
                new_pairs[x] = y
                break
        else:
            raise ValueError(f"Compatible candidate {x}")

    needed = {x + y for x, y in new_pairs.items()}
    old_pairs = {a + b: (a, b) for a, b in combinations_with_replacement(marks, 2)
                 if a + b in needed}
    with path.open("w", encoding="ascii", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(COLUMNS)
        for x, y in new_pairs.items():
            writer.writerow((x, y, *old_pairs[x + y]))


def verify(marks, path):
    source = set(marks)
    if len(marks) != 2000 or sum(a <= CAP for a in marks) != 16:
        raise ValueError("Incorrect number of source marks inside rank-four cap")
    if Fraction(149, 128) * 5 * 4**4 != CAP:
        raise ValueError("Wrong rank-four cap")

    excluded = set()
    with path.open(encoding="ascii", newline="") as data:
        reader = csv.reader(data)
        if next(reader, None) != COLUMNS:
            raise ValueError("Incorrect CSV columns")
        for row in reader:
            x, y, a, b = map(int, row)
            if x in excluded or x in source or not 0 <= x <= CAP:
                raise ValueError(f"Unexpected candidate {x}")
            if a not in source or b not in source or a > b or (y != x and y not in source):
                raise ValueError(f"Invalid unordered pairs for {x}")
            if x + y != a + b or sorted((x, y)) == [a, b]:
                raise ValueError(f"Incorrect collision for {x}")
            excluded.add(x)
    if excluded != set(range(CAP + 1)) - source:
        raise ValueError("Missing candidate")
    return {
        "witness_sha256": WITNESS_HASH,
        "deletion_sha256": DELETION_HASH,
        "certificate_sha256": sha256(path.read_bytes()).hexdigest(),
        "added_mark": 202,
        "retained_ruler_size": len(marks),
        "coordinate_index": 16,
        "retained_coordinate": marks[16],
        "previous_coefficient": "149/128",
        "cap_at_index_16": CAP,
        "retained_coordinates_at_most_cap": 16,
        "needed_coordinates_at_most_cap": 17,
        "incompatible_additional_coordinates": len(excluded),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    options = parser.parse_args()
    marks = checked_marks()
    certificate = ROOT / "h11-repair-saturation.csv"
    if options.generate:
        write_certificate(marks, certificate)
    print(json.dumps(verify(marks, certificate), indent=2))
