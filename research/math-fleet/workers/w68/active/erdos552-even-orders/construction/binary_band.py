"""Construct exact even-regular graphs on every order k*q through q^2 in GF(q)."""

import hashlib
import json
from itertools import combinations

from square_band_graph import verify
from verify_certificates import graph_statistics


class BinaryField:
    """Small polynomial-basis fields. Check inverses for every nonzero label."""

    polynomials = {2: 0b11, 4: 0b111, 8: 0b1011, 16: 0b10011, 32: 0b100101}

    def __init__(self, q):
        polynomial = self.polynomials[q]
        self.q = q
        self.mul = []
        for x in range(q):
            row = []
            for y in range(q):
                product, a, b = 0, x, y
                while b:
                    if b & 1:
                        product ^= a
                    a <<= 1
                    if a & q:
                        a ^= polynomial
                    b >>= 1
                row.append(product)
            self.mul.append(row)
        self.inv = {x: self.mul[x].index(1) for x in range(1, q)}


def edge(x, y):
    return (min(x, y), max(x, y))


def lower_graph(field, k, n):
    q, mul = field.q, field.mul
    if not (2 <= k <= q - 2 and k % 2 == 0 and k * q <= n <= q * q):
        raise ValueError("order or degree outside the lower construction")
    t = min(n // q, q - 1)
    r = n - t * q
    # Put a=1. The involution on field columns is x -> 1+1/(x+1).
    pairs = []
    for x in range(2, q):
        partner = 1 ^ field.inv[x ^ 1]
        if x < partner:
            pairs.append((x, partner))
    assert len(pairs) == (q - 2) // 2
    chosen = [x for pair in pairs[: k // 2] for x in pair]
    columns = chosen + [x for x in range(q) if x != 1 and x not in chosen][: t - k]
    edges = set()
    for i, j in combinations(range(t), 2):
        if t > k and min(j - i, t + i - j) > k // 2:
            continue
        x, u = columns[i], columns[j]
        for y in range(q):
            edges.add(edge(i * q + y, j * q + (mul[x][u] ^ y)))
    if t == k:
        for i, x in enumerate(columns):
            for y in range(q):
                z = mul[x][x] ^ y
                if y < z:
                    edges.add(edge(i * q + y, i * q + z))
    for y in range(r):
        new_vertex = t * q + y
        for i in range(0, k, 2):
            u = i * q + (columns[i] ^ y)
            v = (i + 1) * q + (columns[i + 1] ^ y)
            edges.remove(edge(u, v))
            edges.add(edge(u, new_vertex))
            edges.add(edge(v, new_vertex))
    return sorted(edges)


def upper_graph(field, r):
    q, mul = field.q, field.mul
    if not 1 <= r <= q:
        raise ValueError("use 1 through q column centers")
    edges = set()
    for x, u in combinations(range(q), 2):
        for y in range(q):
            edges.add(edge(x * q + y, u * q + (mul[x][u] ^ y)))
    for x in range(q):
        for y in range(q):
            if x < r:
                edges.add(edge(x * q + y, q * q + x))
            else:
                z = mul[x][x] ^ y
                if y < z:
                    edges.add(edge(x * q + y, x * q + z))
    return sorted(edges)


def record(field, k, orders, generator, name):
    rows = []
    for n in orders:
        edges = generator(n)
        proof = verify(n, k, edges)
        degrees, single, c4 = graph_statistics(n, edges)
        assert degrees == {k} and c4 == 0
        assert single == n * k * (k - 1) // 2 == proof["pairs_with_one_common_neighbor"]
        rows.append(f"{n} {k} {proof['edge_list_sha256']}\n")
    return {
        "q": field.q, "k": k, "family": name,
        "first_order": orders[0], "last_order": orders[-1], "order_count": len(rows),
        "order_degree_edge_digest_list_sha256": hashlib.sha256("".join(rows).encode()).hexdigest(),
    }


def main():
    receipts = []
    for q in (2, 4, 8, 16):
        f = BinaryField(q)
        for k in range(2, q, 2):
            receipts.append(record(f, k, range(k * q, q * q + 1),
                                   lambda n: lower_graph(f, k, n), "lower"))
        receipts.append(record(f, q, range(q * q + 1, q * q + q + 1),
                               lambda n: upper_graph(f, n - q * q), "upper"))
    print(json.dumps(receipts, indent=2))


if __name__ == "__main__":
    main()
