"""Exact graph and independent-set model for the registered Vega16 heavy-core step.

The order is inl 0..7 followed by inr 0..7. The formulas below transcribe
OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2. The exhaustive
subset audit uses Python integers only.
"""
from itertools import combinations
import json

ORDER = 16
ALL = (1 << ORDER) - 1


def adjacent(x, y):
    if y < x:
        return adjacent(y, x)
    if y < 8:
        return 3 <= (y - x) % 8 <= 5
    if x < 8:
        crown = y - 8
        return ((crown in (0, 3) and x < 3)
                or (crown in (4, 1) and 3 <= x < 6)
                or (crown in (2, 5) and 6 <= x))
    a, b = x - 8, y - 8
    if b < 6:
        return (a + 1) % 6 == b or (b + 1) % 6 == a
    return (b == 6 and a in (0, 2, 4)) or (b == 7 and a in (1, 3, 5, 6))


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


NEIGHBORS = tuple(sum(1 << j for j in range(ORDER) if adjacent(i, j)) for i in range(ORDER))
EDGES = tuple((a, b) for a, b in combinations(range(ORDER), 2) if adjacent(a, b))


def independent(mask):
    return all(not (NEIGHBORS[i] & mask) for i in vertices(mask))


def maximal_independent(mask):
    return independent(mask) and all(NEIGHBORS[i] & mask for i in vertices(ALL ^ mask))


def exact_half(weights):
    """Return the optimal extreme half for integral masses of even total.

    The answer is (ordered energy, saturated mask, pivot, mass at pivot).
    All mask sums, neighbor sums and induced-edge energies are integers.
    """
    if len(weights) != ORDER or any(type(x) is not int or x < 0 for x in weights):
        raise ValueError("expected 16 nonnegative integer masses")
    total = sum(weights)
    if not total or total % 2:
        raise ValueError("expected a positive even total mass")
    half = total // 2
    mass = [0] * (ALL + 1)
    energy = [0] * (ALL + 1)
    for mask in range(1, ALL + 1):
        bit = mask & -mask
        previous = mask ^ bit
        j = bit.bit_length() - 1
        mass[mask] = mass[previous] + weights[j]
        energy[mask] = energy[previous] + 2 * weights[j] * mass[previous & NEIGHBORS[j]]
    best = None
    for mask, weight in enumerate(mass):
        if weight > half:
            continue
        missing = half - weight
        for j in vertices(ALL ^ mask):
            if missing <= weights[j]:
                score = energy[mask] + 2 * missing * mass[mask & NEIGHBORS[j]]
                if best is None or score < best[0]:
                    best = score, mask, j, missing
    return best


def audit():
    independent_masks = [s for s in range(ALL + 1) if independent(s)]
    maximal = [s for s in independent_masks if maximal_independent(s)]
    assert all(not adjacent(i, i) for i in range(ORDER))
    assert all(adjacent(i, j) == adjacent(j, i) for i in range(ORDER) for j in range(ORDER))
    assert all(not (NEIGHBORS[i] & NEIGHBORS[j]) for i, j in EDGES)
    assert all(any(s & t == s for t in maximal) for s in independent_masks)
    return {"edges": EDGES, "degrees": [b.bit_count() for b in NEIGHBORS],
            "independent_sets": len(independent_masks), "maximal_independent_masks": maximal,
            "independence_number": max(s.bit_count() for s in maximal),
            "triangle_count": 0, "ordered_edge_terms": 2 * len(EDGES)}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
