"""Exact arithmetic for the finite source comparison in subgroup-source-fidelity.md."""

from math import comb, factorial


# Holt, table p. 2, degrees 1..16. Counts up to permutation conjugacy.
PRIMITIVE_SMALL = (1, 1, 2, 2, 5, 4, 7, 7, 11, 9, 8, 6, 9, 4, 6, 22)
# Bailey et al., p. 2. Total across all degrees 2..4095, so an upper
# bound at any individual degree in that interval.
PRIMITIVE_TOTAL = 24558

# A005432, degrees 0..18, actual labeled subgroups. Degree zero is included.
LABELED = (
    1, 1, 2, 6, 30, 156, 1455, 11300, 151221, 1694723, 29594446,
    404126228, 10594925360, 175238308453, 5651774693595, 117053117995400,
    5320744503742316, 125889331236297288, 7598016157515302757,
)


def passes_theorem_17(n):
    # Raise both sides of 24^((n²-1)/6) (n!)² 2^(17n) <= 2^(n²) to 6.
    left = 24 ** (n*n - 1) * factorial(n)**12 * 2**(102*n)
    return left <= 2**(6*n*n)


def main():
    assert len(PRIMITIVE_SMALL) == 16
    primitive_bounds = [0, *PRIMITIVE_SMALL] + [PRIMITIVE_TOTAL] * (93 - 16)
    assert all(primitive_bounds[d] <= 2**(d - 2) for d in range(2, 94))
    print("Primitive bounds: Holt's counts in degrees 2..16; 24,558 < 2^15 thereafter.")

    wreath = [0, 1]
    for d in range(2, 94):
        choices = primitive_bounds[d]
        for a in range(2, d // 2 + 1):
            if d % a == 0:
                choices += primitive_bounds[a] * wreath[d // a]
        assert choices <= 2**(d - 1)
        wreath.append(choices)
        assert sum(comb(d - 1, k - 1) * 2**(d - k) for k in range(1, d + 1)) == 3**(d - 1)
    print("Wreath recurrence and ordered-composition bound checked in degrees 2..93.")

    assert len(LABELED) == 19 and LABELED[0] == 2**0
    assert all(s < 2**(n*n) for n, s in enumerate(LABELED) if n >= 1)
    print("Exact labeled counts: equality at 0, strict inequality at 1..18.")
    assert 24**3 < 2**14
    smallest_bit_margin = None
    for n in range(19, 94):
        # If B_n = 8*3^(n-1)*(n!)²*2^(49(n-1)²/81), check B_n^81.
        left = (8 * 3**(n - 1) * factorial(n)**2)**81 * 2**(49*(n - 1)**2)
        target_exponent = 81*n*n
        assert left < 2**target_exponent
        bit_margin = target_exponent - left.bit_length()
        if smallest_bit_margin is None or bit_margin < smallest_bit_margin[0]:
            smallest_bit_margin = (bit_margin, n)
    print("Derived bound: all 75 degrees 19..93 satisfy B_n^81 < 2^(81n²).")
    print("Minimum of 81n² - bit_length(B_n^81):", *smallest_bit_margin, "(margin, degree).")

    hits = [n for n in range(1, 120) if passes_theorem_17(n)]
    assert hits == [119]
    print("Published Theorem 17 bound: first passing degree is 119; none in 19..93.")


if __name__ == "__main__":
    main()
