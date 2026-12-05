"""Certify genuine signed minors only for charts outside the W01 component rank bound."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "stellar-coarse"))
from classify_cores import boundary_matrix, determinant, echelon


def certify(matrix, available, number, counts):
    greedy, _ = echelon(matrix, available, 2)
    if len(greedy) < number:
        counts["binary_deficient"] += 1
        return
    if abs(determinant([matrix[i] for i in greedy])) == 1:
        counts["first_actual_unit"] += 1
        return
    for prime in [3, 5, 7, 11, 13]:
        basis, _ = echelon(matrix, available, prime)
        if len(basis) < number:
            counts[f"deficient_mod_{prime}"] += 1
            return
    rng = random.Random(109)
    order = available.copy()
    for trial in range(96):
        rng.shuffle(order)
        basis, _ = echelon(matrix, order, 2)
        if abs(determinant([matrix[i] for i in basis])) == 1:
            counts["other_actual_unit"] += 1
            return
    raise ArithmeticError(("no certified physical unit", available, matrix))


def main(path, h, cell_vertices=4):
    counts = Counter()
    with path.open() as source:
        for line in source:
            family = tuple(map(int, line.split()))
            assert len(family) == len(set(family)) == h
            assert all(t.bit_count() == cell_vertices and t < 256 for t in family)
            counts["isotypes"] += 1
            rows, matrix = boundary_matrix(family)
            shared = [i for i, vec in enumerate(matrix) if sum(map(abs, vec)) >= 2]
            if len(shared) <= h + 9:
                continue
            singles = len(rows) - len(shared)
            max_drop = min((cell_vertices - 2) * h - 20 - singles, len(shared) - (h + 10))
            assert max_drop >= 0
            counts["eligible_isotypes"] += 1
            for k in range(max_drop + 1):
                for deleted in combinations(shared, k):
                    available = [i for i in shared if i not in deleted]
                    certify(matrix, available, h, counts)
    print(json.dumps({"h":h,"counts":dict(counts)}, sort_keys=True))


if __name__ == "__main__":
    main(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 4)
