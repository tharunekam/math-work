"""Classify odd ternary words of lengths 1, 3, 5, and check the five-support links."""
from itertools import combinations, product
import json


def word(symbols, support, dimension):
    result = [0] * dimension
    for i, v in zip(support, symbols):
        result[i] = v
    return tuple(result)


def neg(v):
    return tuple((-a) % 3 for a in v)


def difference(v, w):
    return tuple((a - b) % 3 for a, b in zip(v, w))


def sum_vectors(v, w):
    return difference(v, neg(w))


def words(symbols, n):
    return [word(symbols, s, n) for s in combinations(range(n), len(symbols))]


def signed_word(symbols):
    return ''.join('+' if a == 1 else '-' for a in symbols)


def projective_face_exists(symbols):
    # A dependence among three directions sees each active coordinate at least twice.
    # Hence its ordered support union fits into floor(3*length/2) slots.
    positives = words(symbols, 3 * len(symbols) // 2)
    allowed = set(positives) | {neg(v) for v in positives}
    return any(sum_vectors(a, b) in allowed or difference(a, b) in allowed
               for a, b in combinations(positives, 2))


def link_counts(symbols):
    positives = words(symbols, 10)
    generators = positives + [neg(v) for v in positives]
    allowed = set(generators)
    assert len(allowed) == 504
    rows = [0] * len(generators)
    edges = []
    for i, j in combinations(range(len(generators)), 2):
        if difference(generators[i], generators[j]) in allowed:
            edges.append((i, j))
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    tripled = sum((rows[i] & rows[j]).bit_count() for i, j in edges)
    assert tripled == 0
    return {"edges": len(edges), "triangles": tripled // 3}


def audit():
    faces = []
    tested = 0
    for size in (1, 3, 5):
        for symbols in product((1, 2), repeat=size):
            tested += 1
            if projective_face_exists(symbols):
                faces.append(signed_word(symbols))
    expected = {(1, 2, 1, 1, 1), (1, 1, 2, 1, 1), (1, 1, 1, 2, 1)}
    expected |= {neg(v) for v in expected}
    assert set(faces) == {signed_word(v) for v in expected}
    examples = {2: ("01234", "12356", "03456"), 3: ("01234", "23456", "01356"),
                4: ("23456", "01345", "01236")}
    counts = []
    for position in range(1, 6):
        symbols = [2 if i == position else 1 for i in range(1, 6)]
        if position in examples:
            a, b, c = [word(symbols, tuple(map(int, digits)), 7) for digits in examples[position]]
            assert sum_vectors(a, b) == c and len({a, b, c, neg(a), neg(b), neg(c)}) == 6
        counts.append(link_counts(symbols))
    assert [r["edges"] for r in counts] == [252, 2412, 972, 2412, 252]
    return {"tested_words": tested, "projective_face_words": sorted(faces),
            "support_examples": examples, "ten_coordinate_link_counts": counts}


if __name__ == "__main__":
    print(json.dumps(audit(), sort_keys=True))
