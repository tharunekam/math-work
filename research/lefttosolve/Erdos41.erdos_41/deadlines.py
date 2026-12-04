"""Exact finite B3 deadline search. Uses integer arithmetic and exhaustive DFS."""

from fractions import Fraction
from itertools import combinations_with_replacement
import json
import sys


def witness(cap):
    """Return the first admissible increasing tuple, or None after exhaustion."""
    if not cap:
        return (), [1]
    visits = [0] * (len(cap) + 1)
    visits[0] = 1
    # Subtracting the first entry preserves all equalities and only lowers entries.
    # Thus fixing the first entry to zero preserves feasibility.
    def extend(prefix, singles, pairs, triples):
        depth = len(prefix)
        visits[depth] += 1
        if depth == len(cap):
            return prefix
        for x in range(prefix[-1] + 1, cap[depth] + 1):
            with_one = pairs << x
            with_two = singles << (2 * x)
            if triples & (with_one | with_two) or with_one & with_two:
                continue
            # 3*x strictly exceeds the three other layers. Inside a layer,
            # collisions have already been excluded by the old B3 property.
            found = extend(prefix + (x,), singles | (1 << x),
                           pairs | (singles << x) | (1 << (2 * x)),
                           triples | with_one | with_two | (1 << (3 * x)))
            if found is not None:
                return found
        return None

    return extend((0,), 1, 1, 1), visits


def certify(depth):
    """Minimize max_i a[i]/(i+1)^3 exactly, over all increasing B3 tuples."""
    if depth < 2:
        raise ValueError("depth must be at least 2")
    def caps(r):
        return [r.numerator * (i + 1) ** 3 // r.denominator for i in range(depth)]
    upper = Fraction(1)
    while witness(caps(upper))[0] is None:
        upper *= 2
    # Feasibility changes only at one of these rational breakpoints.
    levels = sorted({Fraction(x, (i + 1) ** 3) for i in range(depth)
                     for x in range(caps(upper)[i] + 1)})
    lo, hi = 0, len(levels) - 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if witness(caps(levels[mid]))[0] is None:
            lo = mid
        else:
            hi = mid
    optimum = levels[hi]
    sequence, _ = witness(caps(optimum))
    below = [(optimum.numerator * (i + 1) ** 3 - 1) // optimum.denominator
             for i in range(depth)]
    impossible, counts = witness(below)
    assert impossible is None and sequence is not None
    sums = [sum(t) for t in combinations_with_replacement(sequence, 3)]
    assert len(sums) == len(set(sums))
    return {"depth": depth, "optimal_max_ratio": str(optimum),
            "witness": sequence, "strictly_below_caps": below,
            "strictly_below_nodes_by_depth": counts, "distinct_triple_sums": len(sums)}


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        print(json.dumps(certify(n)), flush=True)
