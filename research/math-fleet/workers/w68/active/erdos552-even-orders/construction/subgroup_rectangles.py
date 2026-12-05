"""Check the subgroup construction on all 15 exceptional mixed offsets at q=61."""
import argparse
import hashlib
import json
from itertools import combinations

from odd_prime_band import construct_on_columns, cycle, edge, matching
from verify_certificates import graph_statistics


def supply(q, k, t, j):
    b = q - 1 - t
    subgroup = [x for x in range(1, q) if pow(x, b, q) == 1]
    assert len(subgroup) == b and 1 <= j <= b
    return complete_reservations(q, k, t, subgroup, subgroup[:j])


def complete_reservations(q, k, t, omitted, constants):
    cols = [x for x in range(1, q) if x not in omitted]
    assert len(cols) == t and len(set(constants)) == len(constants)
    switches = []
    for c in constants:
        pairs = [(a, d) for a, d in combinations(cols, 2) if a * d % q == c]
        assert len(pairs) >= k // 2
        switches.append((c, pairs[:k // 2]))
    reserved = {p for _, pairs in switches for p in pairs}
    triple = list(next(tri for tri in combinations(cols, 3)
                       if not (set(combinations(tri, 2)) & reserved))) if t % 2 else []
    center_pairs = matching([x for x in cols if x not in triple], reserved)
    assert center_pairs is not None
    protected = reserved | {edge(a, d) for a, d in center_pairs} | set(combinations(triple, 2))
    deficit = t - 1 - k
    deleted = set()
    if deficit % 2:
        assert t % 2 == 0
        deleted = {edge(a, d) for a, d in matching(cols, protected)}
    for _ in range(deficit // 2):
        hamilton = cycle(cols, protected | deleted)
        assert len(hamilton) == t
        deleted |= hamilton
    return cols, switches, center_pairs, triple, set(combinations(cols, 2)) - deleted


def check_two_walks(n, k, edges):
    """For one origin at a time, check repeated endpoints of two-edge walks."""
    rows = [[] for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n
        rows[u].append(v)
        rows[v].append(u)
    assert all(len(row) == len(set(row)) == k for row in rows)
    bits = [sum(1 << v for v in row) for row in rows]
    for u, row in enumerate(rows):
        reached = 0
        for v in row:
            endpoints = bits[v] ^ (1 << u)
            assert not reached & endpoints
            reached |= endpoints
        assert reached.bit_count() == k * (k - 1)


def square_class_supply(q, k, t, j):
    b, s = q - 1 - t, q - k
    generator = next(g for g in range(2, q)
                     if len({pow(g, e, q) for e in range(q - 1)}) == q - 1)
    if s == 7 and b == 5:
        return supply(q, k, t, j)
    if (s, b) == (7, 4) or (s, b) == (9, 5):
        exponents = [0, 2, 1, 5, 9][:b]
        omitted = [pow(generator, e, q) for e in exponents]
        constants = [pow(generator, a + d, q) for a in exponents[:2] for d in exponents[2:]]
    else:
        assert 2 * b <= s - 1
        omitted = list(range(1, b + 1))
        constants = [pow(generator, e, q) for e in range(1, q - 1, 2)]
    return complete_reservations(q, k, t, omitted, constants[:j])


def unrestricted_three_supply(q, k, t, j):
    if t != q - 6:
        return square_class_supply(q, k, t, j)
    g = next(g for g in range(2, q) if len({pow(g, e, q) for e in range(q - 1)}) == q - 1)
    omitted = [pow(g, e, q) for e in range(5)]
    constants = [pow(g, e, q) for e in (3, 4, 5)]
    assert 1 <= j <= 3
    return complete_reservations(q, k, t, omitted, constants[:j])


def delete_one(q, k):
    squares = {a*a % q for a in range(1, q)}
    c = next(a for a in range(1, q) if a not in squares)
    matches = [(a, b) for a, b in combinations(range(1, q), 2) if a*b % q == c][:k // 2]
    paired = [x for pair in matches for x in pair]
    spare = next(x for x in range(1, q) if x not in paired)
    columns = [0, spare, *paired]
    withheld = {(0, spare), *matches}
    index = {a: i for i, a in enumerate(columns)}
    point = lambda a, z: index[a] * q + z % q
    y = -c * pow(2, -1, q) % q
    deleted = point(0, y)
    edges = {edge(point(a, v), point(b, a*b-v))
             for a, b in combinations(columns, 2) if edge(a, b) not in withheld
             for v in range(q)}
    edges = {e for e in edges if deleted not in e}
    edges.update(edge(point(a, -y), point(b, -y)) for a, b in matches)
    return sorted((u - int(u > deleted), v - int(v > deleted)) for u, v in edges)


def mixed_certificate(q, k, column_supply, unrestricted_three=False):
    records = []
    for t in range(q - 6, q - 1):
        for j in range(1, q - t):
            n = t * q + t + j
            if unrestricted_three and t == q - 6 and j == 5:
                edges = delete_one(q, k)
            else:
                pole = unrestricted_three and t == q - 6 and j == 4
                edges = construct_on_columns(q, k, n, lambda f, columns, extra:
                                             column_supply(f, k, columns, extra), pole=pole)
            check_two_walks(n, k, edges)
            ds, ones, c4 = graph_statistics(n, edges)
            assert ds == {k} and ones == n * k * (k - 1) // 2 and c4 == 0
            raw = ''.join(f'{u} {v}\n' for u, v in edges).encode()
            records.append(dict(n=n, t=t, extra=j, edges=len(edges),
                                sha256=hashlib.sha256(raw).hexdigest()))
    assert len(records) == 15
    return dict(q=q, degree=k, exceptional_orders=records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--square-class-examples', action='store_true')
    parser.add_argument('--unrestricted-three', action='store_true')
    args = parser.parse_args()
    if args.unrestricted_three:
        results = mixed_certificate(29, 22, unrestricted_three_supply, unrestricted_three=True)
    elif args.square_class_examples:
        results = [mixed_certificate(q, k, square_class_supply) for q, k in [(31, 24), (29, 20)]]
    else:
        results = mixed_certificate(61, 54, supply)
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
