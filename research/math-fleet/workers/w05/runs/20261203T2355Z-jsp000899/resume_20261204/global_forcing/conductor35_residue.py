"""Exact clique upper certificates in F_7[t]/(t^4+t+1) for conductor 35."""
from collections import Counter
from itertools import product
import json


P = 7
N = P**4
COEFF = tuple(tuple((a // P**j) % P for j in range(4)) for a in range(N))


def encode(c):
    return sum((value % P) * P**j for j, value in enumerate(c))


def sub(a, b):
    return encode(x - y for x, y in zip(COEFF[a], COEFF[b]))


def mul(a, b):
    c = [0] * 7
    for i, x in enumerate(COEFF[a]):
        for j, y in enumerate(COEFF[b]):
            c[i + j] += x * y
    for i in range(6, 3, -1):
        c[i - 3] -= c[i]
        c[i - 4] -= c[i]
    return encode(c[:4])


def power(a, n):
    value = 1
    while n:
        if n % 2:
            value = mul(value, a)
        a = mul(a, a)
        n //= 2
    return value


def main():
    # In the four-dimensional quotient, Fermat's identity for all 2400 nonzero
    # elements gives a multiplicative inverse for each and proves it is a field.
    assert all(power(a, N - 1) == 1 for a in range(1, N))
    allowed = {a for a in range(1, N) if power(a, 480) == 1}
    subfield = {a for a in range(N) if power(a, 49) == a}
    assert len(allowed) == 480 and len(subfield) == 49
    assert all(sub(0, a) in allowed for a in allowed)
    pair_extensions = {a for a in allowed if sub(a, 1) in allowed}
    assert subfield - {0, 1} <= pair_extensions
    possible = sorted(pair_extensions - subfield)
    edges = {a: {b for b in pair_extensions if sub(a, b) in allowed}
             for a in pair_extensions}
    rows = []
    for a in possible:
        remaining = sorted(edges[a])
        adjacency = {b: edges[b].intersection(remaining) for b in remaining}
        # A partition into independent sets suffices. Pick highest saturation
        # degree first, with deterministic degree/index tie breaks.
        colors = {}
        while len(colors) < len(remaining):
            uncolored = (b for b in remaining if b not in colors)
            def priority(b):
                adjacent_colors = {colors[c] for c in adjacency[b] if c in colors}
                return len(adjacent_colors), len(adjacency[b]), -b
            b = max(uncolored, key=priority)
            used = {colors[c] for c in adjacency[b] if c in colors}
            color = next(i for i in range(len(remaining) + 1) if i not in used)
            colors[b] = color
        groups = [[b for b in remaining if colors[b] == j]
                  for j in range(max(colors.values(), default=-1) + 1)]
        assert sorted(b for group in groups for b in group) == remaining
        for group in groups:
            assert all(sub(b, c) not in allowed for b, c in product(group, repeat=2))
        rows.append({"third": a, "available": len(remaining), "independent_sets": groups})
    print(json.dumps({
        "modulus": "t^4+t+1 over F7",
        "field_size": N, "subgroup_size": len(allowed),
        "normalized_pair_extensions": len(pair_extensions),
        "non_subfield_thirds": len(possible),
        "upper_bound_on_nonline_clique": 3 + max(len(row["independent_sets"]) for row in rows),
        "available_histogram": dict(sorted(Counter(row["available"] for row in rows).items())),
        "color_count_histogram": dict(sorted(Counter(len(row["independent_sets"]) for row in rows).items())),
        "certificates": rows
    }, indent=2))


if __name__ == "__main__":
    main()
