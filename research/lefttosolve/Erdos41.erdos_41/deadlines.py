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
    if cap[0] < 0:
        return None, visits
    # Subtracting the first entry preserves all equalities and only lowers entries.
    # Thus fixing the first entry to zero preserves feasibility.
    def extend(prefix, pair_values, triples):
        depth = len(prefix)
        visits[depth] += 1
        if depth == len(cap):
            return prefix
        # For x > max(prefix), collisions involving one new x versus zero
        # forbid differences 3A - 2A. Collisions involving two versus zero
        # forbid x when 2x belongs to 3A - A. A collision between one and
        # two copies is covered by the first test after padding with 0 in A.
        # Three copies exceed every other sum.
        forbidden = 0
        for pair in pair_values:
            forbidden |= triples >> pair
        stop = cap[depth] + 1
        if stop <= prefix[-1] + 1:
            return None
        candidates = ((1 << stop) - (1 << (prefix[-1] + 1))) & ~forbidden
        if candidates <= 0:
            return None
        twice_forbidden = 0
        for a in prefix:
            twice_forbidden |= triples >> a
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            x = bit.bit_length() - 1
            if (twice_forbidden >> (2 * x)) & 1:
                continue
            new_pairs = tuple(x + a for a in prefix) + (2 * x,)
            new_triples = triples | (1 << (3 * x))
            for pair in pair_values:
                new_triples |= 1 << (pair + x)
            for a in prefix:
                new_triples |= 1 << (2 * x + a)
            found = extend(prefix + (x,), pair_values + new_pairs, new_triples)
            if found is not None:
                return found
        return None

    return extend((0,), (0,), 1), visits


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
