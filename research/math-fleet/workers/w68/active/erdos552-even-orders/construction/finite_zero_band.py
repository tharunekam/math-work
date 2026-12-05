"""Exact c=0 bands using GF(q) and GF(q+1), for q = 4, 8, 16."""

import json
from itertools import combinations

from binary_band import BinaryField, edge, lower_graph, record


def operations(size, binary):
    if binary:
        field = BinaryField(size)
        return lambda x, y: x ^ y, lambda x, y: field.mul[x][y], lambda x: x
    if size in (5, 17):
        return (lambda x, y: (x + y) % size, lambda x, y: (x * y) % size,
                lambda x: (-x) % size)
    if size != 9:
        raise ValueError("unsupported finite test field")
    # Label a+bi by a+3b with i²=-1 over GF(3).
    def add(x, y):
        return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)

    def mul(x, y):
        a, b, c, d = x % 3, x // 3, y % 3, y // 3
        return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)

    return add, mul, lambda x: (-x % 3) + 3 * (-(x // 3) % 3)


def rectangle(t, size, r, binary):
    """Use t even columns of size size with degree k=t-2 and r centers."""
    k = t - 2
    add, mul, neg = operations(size, binary)
    edges = set()
    for a, b in combinations(range(t), 2):
        if min(b - a, t + a - b) > k // 2:
            continue
        for y in range(size):
            z = add(mul(a, b), neg(y))
            edges.add(edge(a * size + y, b * size + z))
    for a in range(0, r - 1, 2):
        b = a + 1
        for y in range(k):
            z = add(mul(a, b), neg(y))
            u, v = a * size + y, b * size + z
            edges.remove(edge(u, v))
            edges.add(edge(u, t * size + a))
            edges.add(edge(v, t * size + b))
    if r % 2:
        a, b = r - 1, r
        reflection = [add(mul(b, b), neg(z)) for z in range(size)]
        pairs = [(z, w) for z, w in enumerate(reflection) if z < w]
        assert len(pairs) >= k // 2
        for z, w in pairs[: k // 2]:
            edges.add(edge(b * size + z, b * size + w))
            for label in (z, w):
                y = add(mul(a, b), neg(label))
                u, v = a * size + y, b * size + label
                edges.remove(edge(u, v))
                edges.add(edge(u, t * size + a))
    return sorted(edges)


def main():
    receipts = []
    for q in (4, 8, 16):
        field = BinaryField(q)
        k = q - 2

        def generate(n):
            if n <= q * q:
                return lower_graph(field, k, n)
            if n <= q * (q + 1):
                return rectangle(q, q, n - q * q, True)
            return rectangle(q, q + 1, n - q * (q + 1), False)

        receipts.append(record(field, k, range((k + 1) ** 2, (k + 3) ** 2),
                               generate, "complete-c-zero-band"))
    print(json.dumps(receipts, indent=2))


if __name__ == "__main__":
    main()
