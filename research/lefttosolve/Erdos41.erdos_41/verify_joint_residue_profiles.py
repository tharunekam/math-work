"""Verify guarded quartic rows, their mixed modular atoms, and local-test identities."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from verify_double_fibre_spectra import b3, prime_after


def build_row(level, directions, masses, modulus, guard):
    prime = prime_after(max(3 * level, 3))
    capacity = (level + 1) // 2
    total = sum(masses)
    counts = [int(capacity * c / (1 - total)) for c in masses]
    tags = [r for r, count in zip((0, *directions), counts) for _ in range(count)]
    tags.extend([None] * (capacity - len(tags)))
    vertices = []
    for d, tag in zip(range(level // 2 + 1, level + 1), tags):
        for y, offset in [(-d, 0), (d, tag)]:
            if offset is None:
                continue
            top = modulus * (level + y)
            digits = pow(y, 4, prime) + 4 * prime * pow(y, 2, prime)
            vertices.append((top + 4 * guard * digits + top % 2) // 2 + offset)
    return vertices, counts


def local_test(v):
    return sum((i + 1) * n**2 for i, n in enumerate(v)) + sum(v) ** 3


def test_pattern(sizes, modulus, pattern, doubles, atoms):
    touched = {(x - a) % modulus for x in sizes for a in pattern}
    dimension = len(pattern)
    n = sum(sizes.values())
    counts = [[sizes[(t + a) % modulus] for a in pattern] for t in touched]
    assert all(sum(v) <= 2 for v in counts)
    basis = [[int(i == j) for j in range(dimension)] for i in range(dimension)]
    singleton = sum(map(local_test, basis))
    expected = n * singleton
    expected += doubles * sum(local_test([2 * v for v in e]) - 2 * local_test(e) for e in basis)
    support_total = len(sizes) * dimension
    for i, j in combinations(range(dimension), 2):
        gap = pattern[j] - pattern[i]
        correction = local_test([x + y for x, y in zip(basis[i], basis[j])])
        correction -= local_test(basis[i]) + local_test(basis[j])
        expected += atoms[gap] * correction
        support_total -= atoms[gap]
    assert sum(map(local_test, counts)) == expected
    assert len(touched) == support_total
    return len(touched)


def run():
    vectors = [
        ((), (Fraction(0),)),
        ((), (Fraction(1, 2),)),
        ((1, 3, 4), (Fraction(1, 8),) * 4),
        ((1, 3, 4), (Fraction(1, 13), Fraction(2, 13), Fraction(1, 13), Fraction(1, 13))),
        ((1, 3, 4), (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(0))),
        ((2, 7), (Fraction(1, 5), Fraction(1, 5), Fraction(1, 10))),
    ]
    patterns = [(0,), (-3, -2, 0, 1), (0, 1, 3, 4), (0, 2, 7, 9), (0, 1, 4, 10, 12)]
    rows = labels = patterns_checked = pair_labels = 0
    largest_off_target = 0
    for level, (directions, masses) in product((8, 15, 24, 41, 62), vectors):
        prime = prime_after(max(3 * level, 3))
        guard = 100
        base = 3 * (4 * guard * (4 * prime + 1) * prime + 1 + 2 * max((0, *directions)))
        for modulus in (base + (2 - base % 2), prime_after(base)):
            row, expected = build_row(level, directions, masses, modulus, guard)
            labels += b3(row)
            rows += 1
            sizes = Counter(x % modulus for x in row)
            assert max(sizes.values()) <= 2
            doubles = sum(v == 2 for v in sizes.values())
            assert doubles == expected[0]
            atoms = Counter((y-x) % modulus for x in sizes for y in sizes if x != y)
            pair_labels += sum(atoms.values())
            assert [atoms[r] for r in directions] == expected[1:]
            exceptional = {r % modulus for s in directions for r in (s, -s)}
            outside = max((c for r, c in atoms.items() if r not in exceptional), default=0)
            largest_off_target = max(largest_off_target, outside)
            assert outside <= 6 * (len(directions) + 1) ** 2
            assert 2 * (doubles + sum(atoms[r] for r in directions)) <= len(row)
            for pattern in patterns:
                test_pattern(sizes, modulus, pattern, doubles, atoms)
                patterns_checked += 1
    print(f"{rows} ordinary B3 rows; {labels} exact repeated-term triples")
    print(f"{pair_labels} oriented distinct-residue pair labels; peak off-target multiplicity {largest_off_target}")
    print(f"{patterns_checked} exact local multiplicity and translate-union formulas")


if __name__ == "__main__":
    run()
