from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from collections import Counter
import importlib.util
import json
from pathlib import Path

module_path = Path(__file__).with_name("verify-positive-torus.py")
spec = importlib.util.spec_from_file_location("positive_torus", module_path)
torus = importlib.util.module_from_spec(spec)
spec.loader.exec_module(torus)


@lru_cache(None)
def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * entry * determinant(tuple(
        row[:j] + row[j + 1:] for row in matrix[1:]))
               for j, entry in enumerate(matrix[0]) if entry)


def verify():
    terms = [t[:4] for t in torus.terms]
    directions = {tuple(b - a for a, b in zip(left, right))
                  for left, right in combinations(terms, 2)}
    counts = Counter()
    for matrix in combinations(sorted(directions), 4):
        det = abs(determinant(matrix))
        if not det:
            continue
        row_sums = []
        for column in range(4):
            cofactors = [abs(determinant(tuple(
                row[:column] + row[column + 1:]
                for i, row in enumerate(matrix) if i != deleted)))
                         for deleted in range(4)]
            row_sums.append(sum(cofactors))
        counts[Fraction(max(row_sums), det)] += 1
    assert len(directions) == 24 and sum(counts.values()) == 5716 and max(counts) == 3
    return {"directions": len(directions), "nonsingular_matrices": sum(counts.values()),
            "inverse_norms": {str(k): counts[k] for k in sorted(counts)}}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
