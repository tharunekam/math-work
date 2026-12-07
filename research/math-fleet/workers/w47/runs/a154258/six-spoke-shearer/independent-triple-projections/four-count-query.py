"""Exact support-function queries on the stored four-count Fibonacci frontiers."""
from functools import lru_cache
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

@lru_cache
def table(prime):
    with (HERE / f"four-count-masks-{prime}.json").open() as stream:
        row = json.load(stream)
    if row["prime"] != prime:
        raise ValueError("Prime does not match its file")
    return row

def weighted_upper_bound(prime, free, phases, weights):
    """Return (bound, one realizing (r, complement-j, complement-k) witness).

    The complement classes of the two phases may be chosen independently.
    Both ordinary sides within each phase must use that phase's same class.
    For a restricted grid, the result is an upper bound on any union counts.
    """
    row = table(prime)
    free = frozenset(free)
    mask = sum(1 << i for i, q in enumerate(row["support"]) if q in free)
    if not mask:
        raise ValueError("This dataset requires at least one free coordinate on the prime's support")
    if len(weights) != 4 or any(w < 0 for w in weights):
        raise ValueError("Four nonnegative weights are required")
    selected = next(item for item in row["masks"] if item["mask"] == mask)
    target = list(phases)
    matching = [item for item in selected["results"] if item["phases"] == target]
    if len(matching) != 1:
        raise ValueError("Choose (0,3), (1,4), or (2,5) in this order")
    def value(point):
        return sum(w * n for w, n in zip(weights, point[:4]))
    best = max(matching[0]["frontier"], key=value)
    return value(best), tuple(best[4:7])
