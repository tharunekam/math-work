"""Generate compact certificates for inserting a new mark below mark[8]."""
import argparse
import csv
from collections import Counter
from pathlib import Path

import numpy as np


def conflicts(marks):
    n = len(marks)
    values = np.array(marks, dtype=np.int64)
    left, right = np.triu_indices(n)
    unordered_sums = values[left] + values[right]
    order = np.argsort(unordered_sums)
    sums = unordered_sums[order]
    if np.any(sums[:-1] == sums[1:]):
        raise ValueError("The original ruler contains repeated pair sums")
    left, right = left[order], right[order]
    for x in sorted(set(range(marks[8])) - set(marks)):
        new_sums = np.append(values + x, 2*x)
        pos = np.searchsorted(sums, new_sums)
        hits = np.flatnonzero(sums[pos] == new_sums)
        yield x, [(int(k), int(left[pos[k]]), int(right[pos[k]])) for k in hits]


def support(row, n):
    return frozenset(i for i in row if i != n)


def disjoint_rows(rows, n):
    remaining = list(rows)
    while remaining:
        degrees = Counter(i for row in remaining for i in support(row, n))
        def key(row):
            vertices = support(row, n)
            return sum(degrees[i] for i in vertices), tuple(sorted(vertices)), row
        best = min(remaining, key=key)
        yield best
        chosen = support(best, n)
        remaining = [row for row in remaining if chosen.isdisjoint(support(row, n))]


def deletion_set(rows, n):
    remaining = list(rows)
    result = []
    while remaining:
        degrees = Counter(i for row in remaining for i in support(row, n) if i >= 8)
        index = max(degrees, key=lambda i: (degrees[i], i))
        result.append(index)
        remaining = [row for row in remaining if index not in row]
    return sorted(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("marks", type=Path)
    parser.add_argument("outdir", type=Path)
    args = parser.parse_args()
    marks = list(map(int, args.marks.read_text().splitlines()))
    n = len(marks)
    with (args.outdir / "h11-insertion-packing.csv").open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["new_mark", "other_index_or_length", "left_index", "right_index"])
        for x, rows in conflicts(marks):
            pack = list(disjoint_rows(rows, n))
            if len(pack) < 50:
                raise ValueError(f"Insufficient disjoint witnesses for {x}")
            writer.writerows((x, *row) for row in pack[:50])
            if x == 202:
                deleted = deletion_set(rows, n)
                if len(deleted) != 50:
                    raise ValueError("Upper certificate must delete exactly 50 old marks")
                (args.outdir / "h11-insertion-delete.txt").write_text(
                    "".join(f"{marks[i]}\n" for i in deleted))


if __name__ == "__main__":
    main()
