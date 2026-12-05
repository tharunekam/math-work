"""Count labelled Q6 maximizers by distinguished least axis, independently of Aut(Q6)."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import sys

from check_q5_dense_catalog import CubeActions


def count(catalogue, raw):
    rows = {}
    for line in catalogue.splitlines():
        size, mask, cardinality = line.split()
        rows[int(mask, 16)] = int(size), int(cardinality)
    actions = CubeActions()
    identify = lru_cache(None)(actions.orbit)
    totals = Counter()
    for line in raw.splitlines():
        lower, upper, rungs = (int(x, 16) for x in line.split())
        bottom_size, bottom_orbit = rows[lower]
        upper_size = upper.bit_count()
        vertical = rungs.bit_count()
        directions = [vertical]
        for i in range(5):
            directions.append(((lower >> (16*i)) & 65535).bit_count()
                              + ((upper >> (16*i)) & 65535).bit_count())
        assert bottom_size + upper_size + vertical == 132
        assert min(directions) == vertical
        same_orbit = bottom_size == upper_size and identify(lower)[0] == identify(upper)[0]
        orientations = 1 if same_orbit else 2
        marked = orientations * bottom_orbit * 6
        ties = directions.count(vertical)
        totals[ties] += Fraction(marked, ties)
    assert all(t.denominator == 1 for t in totals.values())
    return totals


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 q6_marked_count.py q5_dense_reps.txt q6_132_raw.txt")
    values = count(*(Path(name).read_text() for name in sys.argv[1:]))
    for ties, total in sorted(values.items()):
        print(f"{ties} minimum directions: {total} labelled graphs")
    print(f"total labelled graphs: {sum(values.values())}")
