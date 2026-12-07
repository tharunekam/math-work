"""Verify the unique repair-cost minimizer using the archived H11 certificate."""
import argparse
import csv
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

DIRECTORY = Path(__file__).resolve().parent
FINITE = DIRECTORY.parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rows(path):
    with path.open() as stream:
        return [tuple(map(int, fields)) for fields in list(csv.reader(stream))[1:]]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true",
                        help="also reproduce the extra rows with the archived generator and NumPy")
    regenerate = parser.parse_args().regenerate
    marks_file = FINITE / "h11.txt"
    base_file = FINITE / "h11-insertion-packing.csv"
    upper_file = FINITE / "h11-insertion-delete.txt"
    extra_file = DIRECTORY / "extra-row.csv"
    check(digest(marks_file) == "5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd",
          "Wrong H11 marks")
    check(digest(base_file) == "0fc018a97a2d92d3f914ae3154eba5ff79d7d31ad42c88d463567d28c276b5ff",
          "Wrong base collision certificate")
    marks = list(map(int, marks_file.read_text().split()))
    n = len(marks)
    check(n == 2049 and marks == sorted(set(marks)) and marks[8] == 298, "H11 rank mismatch")
    base = rows(base_file)
    extra = rows(extra_file)
    missing = sorted(set(range(marks[8]))-set(marks))
    check([r[0] for r in extra] == [x for x in missing if x != 202], "Extra-row scope")
    groups = defaultdict(list)
    for x, k, i, j in base:
        groups[x].append((k, i, j))
    check(sorted(groups) == missing and all(len(g) == 50 for g in groups.values()), "Base-row scope")
    if regenerate:
        old = runpy.run_path(str(FINITE / "h11-insertion.py"))
        regenerated = []
        for x, collisions in old["conflicts"](marks):
            ordered = list(old["disjoint_rows"](collisions, n))
            check(ordered[:50] == groups[x], f"Base regeneration for {x}")
            if x != 202:
                regenerated.append((x, *ordered[50]))
        check(regenerated == extra, "Additional row regeneration")
    codes = [0] * marks[8]
    for x, k, i, j in extra:
        groups[x].append((k, i, j))
        codes[x] = (k*2050+i)*2050+j
    lean = (DIRECTORY / "H11InsertionUnique.lean").read_text()
    literal = re.search(r"private def extra : Array ℕ := #\[([0-9,]+)\]", lean)
    check(literal and list(map(int, literal[1].split(","))) == codes, "Lean array differs from CSV")
    for x, constraints in groups.items():
        used = set()
        for k, i, j in constraints:
            check(0 <= k <= n and 0 <= i <= j < n, "Old rank out of bounds")
            check(x + (x if k == n else marks[k]) == marks[i]+marks[j], "Incorrect sum collision")
            support = {i,j,k}-{n}
            check(used.isdisjoint(support), f"Overlapping old marks at insertion {x}")
            used.update(support)
    removed = list(map(int, upper_file.read_text().split()))
    check(len(removed) == len(set(removed)) == 50 and set(removed) <= set(marks), "Invalid repair")
    repaired = sorted((set(marks)-set(removed)) | {202})
    seen = bytearray((2*repaired[-1])//8+1)
    pairs = 0
    for j, a in enumerate(repaired):
        for b in repaired[:j+1]:
            byte, bit = divmod(a+b, 8)
            mask = 1 << bit
            check(not (seen[byte] & mask), "Repeated repaired sum")
            seen[byte] |= mask
            pairs += 1
    check(len(repaired) == 2000 and pairs == 2001000, "Repaired size")
    print(json.dumps(dict(marks_sha256=digest(marks_file), first_50_sha256=digest(base_file),
          extra_row_sha256=digest(extra_file), deleted_marks_sha256=digest(upper_file),
          missing_candidates=len(missing), base_rows=len(base), additional_rows=len(extra),
          unique_minimizer=202, minimum_old_deletions=50, alternate_minimum_lower_bound=51,
          repaired_marks=len(repaired), distinct_repaired_unordered_sums_including_doubles=pairs),
          indent=2))


if __name__ == "__main__":
    main()
