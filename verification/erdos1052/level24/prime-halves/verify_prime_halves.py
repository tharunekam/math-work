"""Replay the modulus-11 obstruction, sector logarithms and seven-half counts."""

from math import isqrt, prod


MODULUS = 11


def divisors(n):
    return sorted({d for i in range(1, isqrt(n) + 1) if n % i == 0
                   for d in (i, n // i)})


def residue_table(k, indices):
    """Factor 1+X^d recursively over odd divisors. All entries are units mod 11."""
    x = pow(53, pow(2, k, 10), MODULUS)
    assert len({pow(x, i, MODULUS) for i in range(5)}) == 5
    sectors = {}
    for d in sorted({v for n in indices for v in divisors(n)}):
        assert d % 2 == 1
        smaller = prod(sectors[v] for v in divisors(d) if v < d) % MODULUS
        half_total = (pow(x, d, MODULUS) + 1) * pow(2, -1, MODULUS)
        sectors[d] = half_total * pow(smaller, -1, MODULUS) % MODULUS
        assert sectors[d] != 0
    return sectors


def surviving_seeds(depth):
    """Prime through 'depth' forces the following half still to divide n."""
    return tuple(p for p in range(MODULUS) if all(
        (1 + (p-1) * pow(2, -j, MODULUS)) % MODULUS
        for j in range(depth + 2)
    ))


def main():
    unit = {pow(6, j, MODULUS): j for j in range(10)}
    assert len(unit) == 10
    assert surviving_seeds(7) == (1, 6)
    assert surviving_seeds(8) == (1,)
    for p in range(2, MODULUS):
        hits = [j for j in range(10) if (p - 1 + 2**j) % MODULUS == 0]
        assert len(hits) == 1
    indices = (1, 5, 7, 35)
    row = residue_table(24, indices)
    assert [row[d] for d in indices] == [5, 9, 6, 2]
    assert [unit[row[d]] for d in indices] == [6, 4, 1, 9]
    x = 9  # 53^(2^24) = 9 modulo 22; all four rational identities are exact at 9.
    assert pow(53, 2**24, 22) == x
    exact = ((x+1)//2, (x**5+1)//(x+1), (x**7+1)//(x+1),
             ((x**35+1)*(x+1))//((x**7+1)*(x**5+1)))
    assert [c % MODULUS for c in exact] == [row[d] for d in indices]
    assert sum(8*unit[row[d]] for d in indices) == 160

    # Independent prime-power pair replay by divisor recurrence, in every period.
    checked = 0
    for k in range(13, 17):
        for r in (3, 7, 13, 17, 19, 23):
            for s in range(4):
                rs = r**s
                values = residue_table(k, (rs, 5*rs))
                left, right = values[rs], values[5*rs]
                assert left != 1 and right != 1
                assert left * right % MODULUS == 1
                assert unit[left] + unit[right] == 10
                checked += 1
    print("Depth seven allows seed residues 1 and 6; depth eight allows only 1.")
    print("Sector residues at level 24:", [row[d] for d in indices])
    print("Seven-half lower counts:", [8 * unit[row[d]] for d in indices])
    print("Prime-power pairs checked independently:", checked)


if __name__ == "__main__":
    main()
