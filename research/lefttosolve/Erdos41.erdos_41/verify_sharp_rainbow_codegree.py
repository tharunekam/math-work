"""Check sharp nonzero displacement examples over actual nonnegative integers."""

from itertools import combinations_with_replacement, product


def example(m, extra):
    base = 16 * (m + extra) + 9
    old = [base**i for i in range(4)]
    delta = old[0] + old[1] - old[2] - old[3]
    marker = base**4
    first = [base ** (5 + i) for i in range(m)]
    second = [marker + j * delta - first[j % m] for j in range(m + bool(extra))]
    second.extend(base ** (5 + m + j) for j in range(max(0, extra - 1)))
    offset = -min(0, min(old + first + second))
    return tuple([x + offset for x in sites] for sites in (old, first, second))


def check(m, extra):
    old, first, second = example(m, extra)
    row = sorted(old + first + second)
    assert len(row) == len(set(row)) and row[0] >= 0
    seen = set()
    for triple in combinations_with_replacement(row, 3):
        value = sum(triple)
        assert value not in seen
        seen.add(value)
    q = {a + b for a, b in product(first, second)}
    d = old[0] + old[1] - old[2] - old[3]
    matches = len(q & {x + d for x in q})
    assert matches == m - (not extra)
    return len(seen), matches


if __name__ == "__main__":
    total_triples = total_matches = 0
    for m in range(2, 31):
        for extra in (0, 1, 2, 6):
            triples, matches = check(m, extra)
            total_triples += triples
            total_matches += matches
    print(f"116 integer B3 examples; {total_triples} distinct triple labels checked; "
          f"{total_matches} matching nonzero displacements counted")
