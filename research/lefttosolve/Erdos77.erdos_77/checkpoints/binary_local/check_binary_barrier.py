"""Independently enumerate the binary graphs and test the finite capacity array."""

from functools import cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


@cache
def exponent(n):
    value = 2 * n // 3
    a = 1
    while a <= n:
        value = max(value, min(max(n - 3 * a, 0), 9 * a))
        a *= 4
    return value


@cache
def size(n):
    return 2 ** exponent(n)


def cap(i, j):
    small, large = sorted((i, j))
    if small <= 1:
        return small
    extra = 2 if small >= 3 else 0
    return max(large, min(size(small) + extra, size(large)))


def graph(dimension):
    q = 2 ** dimension
    vertices = list(range(1, q))
    all_bits = (1 << q) - 2
    red = {
        u: sum(1 << v for v in vertices if u != v and (u & v).bit_count() % 2)
        for u in vertices
    }
    blue = {u: all_bits ^ (1 << u) ^ red[u] for u in vertices}
    for u, v in combinations(vertices, 2):
        assert (red[u] >> v) & 1 == (red[v] >> u) & 1
    by_color = [red, blue]
    max_degrees = [max(mask.bit_count() for mask in masks.values()) for masks in by_color]
    assert 2 * max(max_degrees) <= q
    max_codegrees = []
    for left, right in product(by_color, repeat=2):
        largest = max(
            (left[u] & right[v]).bit_count()
            for u in vertices for v in vertices if u != v
        )
        max_codegrees.append(largest)
    assert 4 * max(max_codegrees) <= q
    triple = None
    if dimension >= 4:
        a, b, c = 3, 12, 15
        assert all((blue[u] >> v) & 1 for u, v in combinations((a, b, c), 2))
        triple = (blue[a] & blue[b] & blue[c]).bit_count()
        assert triple == q // 4 - 4
    fingerprint = sha256()
    for u in vertices:
        fingerprint.update(red[u].to_bytes((q + 7) // 8, "little"))
    return {
        "dimension": dimension,
        "vertices": len(vertices),
        "max_degree_red_blue": max_degrees,
        "max_ordered_codegree_RR_RB_BR_BB": max_codegrees,
        "specified_common_blue_triple": triple,
        "labeled_red_adjacency_sha256": fingerprint.hexdigest(),
    }


def numerical_windows(max_k):
    """Check the numerically stronger degree-window and handshake tests on this finite box."""
    count = 0
    even_corrections = 0
    outcome = sha256()
    for k, l in product(range(3, max_k + 1), repeat=2):
        n = cap(k, l) - 1
        x = n - 1
        a, b = cap(k - 2, l), cap(k, l - 2)
        red_limit, blue_limit = cap(k - 1, l) - 1, cap(k, l - 1) - 1
        low, high = max(0, x - blue_limit), min(x, red_limit)
        assert low <= high
        center = min(high, max(low, (3 * x + a - b) // 6))
        near = range(max(low, center - 2), min(high, center + 2) + 1)
        square = lambda d: (3 * (2 * d - x) - (a - b)) ** 2
        best = min(square(d) for d in near)
        row_sum = n * best
        if n % 2:
            even = min(square(d) for d in near if d % 2 == 0)
            row_sum += even - best
            even_corrections += int(even > best)
        slack = (a - b) ** 2 - 3 * x * (x - 2 * (a + b))
        assert row_sum <= n * slack
        outcome.update(f"{k} {l} {n} {low} {high} {row_sum} {n * slack}\n".encode())
        count += 1
    return {"ordered_cells": count, "parity_corrections": even_corrections,
            "ordered_records_sha256": outcome.hexdigest()}


def main():
    for i, j in product(range(2, 150), repeat=2):
        assert cap(i, j) <= cap(i - 1, j) + cap(i, j - 1)
    for n in range(5, 2049):
        assert size(n) + 2 <= 2 * cap(n - 1, n)
        assert size(n) + 4 <= 4 * cap(n - 2, n)
    for j in range(7):
        a = 4 ** j
        assert exponent(6 * a) == 4 * a
        assert exponent(12 * a) == 9 * a
        assert exponent(12 * a - 3) == 9 * a - 3
        assert cap(12 * a - 3, 12 * a) - 1 < size(12 * a) // 4 - 4
    result = {
        "scope": "Actual binary graphs and a comparison capacity array. No claim about the true Ramsey limit.",
        "graphs": [graph(m) for m in range(2, 10)],
        "erdos_szekeres_cells": 148 ** 2,
        "diagonal_margin_indices": [5, 2048],
        "upper_scale_indices_j": [0, 6],
        "finite_degree_windows": numerical_windows(64),
    }
    Path(__file__).with_name("binary_barrier_census.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
