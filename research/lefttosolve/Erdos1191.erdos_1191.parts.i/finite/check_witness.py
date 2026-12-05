"""Independently verify a capped finite Sidon tuple using positive differences."""

import json
import sys
from pathlib import Path


def verify(path):
    data = json.loads(Path(path).read_text())
    marks = data["marks"]
    horizon = data["horizon"]
    coefficient = data["coefficient"]
    if type(horizon) is not int or horizon < 0 or type(coefficient) is not int or coefficient < 0:
        raise ValueError("Invalid horizon or coefficient")
    if len(marks) != 2 ** horizon + 1 or any(type(x) is not int or x < 0 for x in marks):
        raise ValueError("Invalid marks")
    if any(a >= b for a, b in zip(marks, marks[1:])):
        raise ValueError("Marks must be strictly increasing")
    for k in range(horizon + 1):
        rank = 2 ** k
        if marks[rank] > coefficient * (k + 1) * rank ** 2:
            raise ValueError(f"Dyadic cap violated at rank {rank}")
    gaps = set()
    for i, b in enumerate(marks):
        for a in marks[:i]:
            gap = b - a
            if gap in gaps:
                raise ValueError(f"Positive difference {gap} occurs more than once")
            gaps.add(gap)
    print(f"D={coefficient}, H={horizon}, {len(marks)} marks, {len(gaps)} distinct positive differences")


if __name__ == "__main__":
    verify(sys.argv[1])
