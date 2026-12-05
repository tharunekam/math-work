"""Independent exact replay of the six-cap apex-residue determinant audit."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "stellar-coarse"))
from classify_cores import boundary_matrix, determinant, echelon


def canonical(family):
    classes = defaultdict(list)
    for v in range(8):
        degree = sum(t >> v & 1 for t in family)
        paired = [sum((t >> v & 1) and (t >> w & 1) for t in family)
                  for w in range(8) if w != v]
        classes[(degree, tuple(sorted(paired)))].append(v)
    blocks = [classes[key] for key in sorted(classes)]
    best = None
    for ordering in product(*(permutations(block) for block in blocks)):
        order = [v for part in ordering for v in part]
        signature = tuple(sorted(sum(((t >> v) & 1) << i for i, v in enumerate(order))
                                 for t in family))
        if best is None or signature < best:
            best = signature
    return best


def count(family):
    rows, matrix = boundary_matrix(family)
    shared = [i for i, row in enumerate(matrix) if sum(map(abs, row)) >= 2]
    singles = len(rows) - len(shared)
    result = Counter()
    for extra in range(6 - singles + 1):
        for deleted in combinations(shared, extra):
            available = [i for i in shared if i not in deleted]
            basis, _ = echelon(matrix, available, 2)
            if len(basis) == len(family):
                # On this particular census each first binary basis is a physical unit.
                assert abs(determinant([matrix[i] for i in basis])) == 1
                result["unit"] += 1
            else:
                # A failed mod-two basis is checked over the rationals as well.
                for choice in combinations(available, len(family)):
                    assert determinant([matrix[i] for i in choice]) == 0
                result["rank_deficient"] += 1
    return result


if __name__ == "__main__":
    with open(sys.argv[1]) as source:
        raw = [tuple(map(int, line.split())) for line in source]
    types = {canonical(family) for family in raw}
    counts = Counter()
    for family in types:
        counts.update(count(family))
    assert len(raw) == 1798 and len(types) == 10
    assert counts == {"unit": 170, "rank_deficient": 6}
    print(json.dumps({"presentations": len(raw), "isotypes":len(types), **counts}))
