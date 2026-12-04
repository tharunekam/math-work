"""Produce an exact packing certificate for the infinite double-exponential pattern."""
from fractions import Fraction
from itertools import combinations
import json


def certificate(j, k):
    if j < 2:
        raise ValueError("j must be at least two")
    denominators = [2 ** (2**i) for i in range(j + 1)]
    cells = denominators[j] // 2
    separation = denominators[j - 1] // 2
    if not 1 <= k <= separation:
        raise ValueError("k exceeds the guaranteed repair range")
    # For n >= j the displacement in cell units is at most 1/2.
    # The translation starts at fractional part 1/4, so the infinite tail
    # is wholly inside the untranslated cell.
    assert Fraction(cells, denominators[j]) == Fraction(1, 2)
    rows = []
    for r in range(k):
        offset = cells // 2 + r
        positions = [Fraction(offset) + Fraction(1, 4) + Fraction(cells, d)
                     for d in denominators[:j]]
        assert all(x.denominator != 1 for x in positions)
        hit = sorted({offset, *(int(x) % cells for x in positions)})
        assert all(x < k or x >= cells // 2 for x in hit)
        assert all(x % separation == r for x in hit)
        rows.append(hit)
    assert all(set(left).isdisjoint(right) for left, right in combinations(rows, 2))
    return {"j": j, "q": cells, "k": k, "fixed_core_cells": cells // 2 - k,
            "forced_added_cells": k, "minimum_total_cells": cells // 2,
            "disjoint_witness_rows": rows}


if __name__ == "__main__":
    print(json.dumps(certificate(3, 8), indent=2))
