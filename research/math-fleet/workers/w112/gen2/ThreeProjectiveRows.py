"""Integer replay for three projective-plane matching columns with off-diagonal multiplicity ≤2."""
from itertools import product

RING = ((1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1))


def determinant(first, second, third):
    x, y = first
    z, w = second
    u, v = third
    # Physical columns are (1, 2x, 2y), (2z, 1, 2w), (2u, 2v, 1).
    return 1 - 4 * (x * z + y * u + w * v) + 8 * (x * w * u + y * z * v)


def main():
    arcs = [tuple(RING[(start + i) % 8] for i in range(5)) for start in range(8)]
    cases = 0
    for strips in product(arcs, repeat=3):
        assert any(determinant(*columns) == 1 for columns in product(*strips))
        cases += 1
    print(f"all {cases} semicircle triples admit physical determinant +1")


if __name__ == "__main__":
    main()
