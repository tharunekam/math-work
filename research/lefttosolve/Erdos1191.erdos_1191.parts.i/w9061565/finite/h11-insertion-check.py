"""Check the lower and upper certificates for the deletion cost of improving mark 8."""
import argparse
import csv
import hashlib
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_sidon(values):
    require(values == sorted(set(values)) and values[0] >= 0, "Expected increasing natural marks")
    bits = bytearray(2 * values[-1] // 8 + 1)
    checked = 0
    for i, a in enumerate(values):
        for j in range(i + 1):
            s = a + values[j]
            byte, bit = divmod(s, 8)
            mask = 1 << bit
            require(bits[byte] & mask == 0, f"Repeated sum {s}")
            bits[byte] |= mask
            checked += 1
    return checked


def check(marks_path, packing_path, deletion_path):
    marks = list(map(int, marks_path.read_text().splitlines()))
    n = len(marks)
    require(n == 2049 and marks[8] == 298, "Unexpected starting ruler")
    original_sums = check_sidon(marks)
    candidates = set(range(marks[8])) - set(marks)
    used = {x: set() for x in candidates}
    counts = {x: 0 for x in candidates}
    with packing_path.open(newline="") as data:
        rows = csv.reader(data)
        require(next(rows) == ["new_mark","other_index_or_length","left_index","right_index"],
                "Unexpected columns")
        for fields in rows:
            x, k, i, j = map(int, fields)
            require(x in candidates and 0 <= k <= n and 0 <= i <= j < n, "Invalid row")
            require(x + (x if k == n else marks[k]) == marks[i] + marks[j],
                    "Collision equation failed")
            # x is absent from all old values, so these unordered summands are distinct.
            indices = {i, j} if k == n else {i, j, k}
            require(used[x].isdisjoint(indices), "Rows for this x share an old mark")
            used[x].update(indices)
            counts[x] += 1
    require(set(counts.values()) == {50}, "Missing or extra collision rows")

    deleted = list(map(int, deletion_path.read_text().splitlines()))
    require(len(deleted) == len(set(deleted)) == 50 and set(deleted) <= set(marks),
            "Invalid deletion witness")
    x = 202
    edited = sorted((set(marks) - set(deleted)) | {x})
    require(len(edited) == 2000 and edited[8] == x, "Upper witness fails to improve mark 8")
    edited_sums = check_sidon(edited)
    # Choose further marks above every old coordinate. If y > 2M then each
    # new y+a is above the previous sums, while 2y is above all the y+a.
    tail = []
    maximum = max(marks[-1], edited[-1])
    for _ in range(n - len(edited)):
        y = 2 * maximum + 1
        require(2*maximum < y and y + maximum < 2*y, "Unsafe extension")
        tail.append(y)
        maximum = y
    require(len(tail) == 49 and edited[8] == 202, "Incorrect extension length")
    return {"original_marks": n, "original_unordered_sums_checked": original_sums,
            "binding_index_zero_based": 8, "old_mark": marks[8],
            "candidate_new_marks": len(candidates), "disjoint_rows_per_candidate": 50,
            "verified_equalities": sum(counts.values()), "minimum_old_marks_removed": 50,
            "new_mark_at_index_8": edited[8], "edited_marks_before_extension": len(edited),
            "edited_unordered_sums_checked": edited_sums,
            "further_high_marks_to_restore_cardinality": len(tail),
            "sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in [marks_path, packing_path, deletion_path]}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["marks", "packings", "deletions"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.marks, args.packings, args.deletions), indent=2))
