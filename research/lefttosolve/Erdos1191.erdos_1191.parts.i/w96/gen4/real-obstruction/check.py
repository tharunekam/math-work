"""Exact integer tests for the real Sidon obstruction; no floating-point cutoffs."""

from itertools import combinations, combinations_with_replacement

K = 128
A = 192 * K


def core(index):
    return K * index * index * index.bit_length()


def dyadic_count(exponent):
    """The positive fractional perturbation gives x_i ≤ 2^j iff y_i < 2^j."""
    bound = 1 << exponent
    lo, hi = 0, 1
    while core(hi) < bound:
        hi *= 2
    while hi - lo > 1:
        middle = (lo + hi) // 2
        if core(middle) < bound:
            lo = middle
        else:
            hi = middle
    return lo


def main():
    number = 180
    unit = 1 << (number + 2)
    marks = [unit * core(m) + (1 << (number - m)) for m in range(1, number + 1)]
    sums = [x + y for x, y in combinations_with_replacement(marks, 2)]
    assert len(set(sums)) == len(sums)
    gaps = sorted(y - x for x, y in combinations(marks, 2))
    assert len(set(gaps)) == len(gaps)
    for count, gap in enumerate(gaps, 1):
        first_cutoff = (gap + unit - 1) // unit
        assert K * count <= 6 * first_cutoff

    # For each integer interval the full E and empty E give the extrema
    # of the relevant convex quadratic; all admissible starts maximize Q.
    base = [core(m) for m in range(1, 41)]
    energy_tests = 0
    for u in [0, 127, 128, 1024, 8192, 65536]:
        for length in [0, 1, 255, 4096, 32768, 131072]:
            available = sum(u <= y < u + length for y in base)
            for width in [1, 2, 257, 4096, 32768]:
                q = sum(max(0, first - max(second - width + 1, u + length) + 1)
                        for first, second in combinations(base, 2))
                for size in range(available + 1):
                    assert (width * size) ** 2 + (length + width - 1) * 2 * q <= (
                        (length + width - 1) * (width * size + width * (width - 1)))
                    energy_tests += 1

    # These are finite checks of the inequalities, not replacements for their limits.
    shell_tests = 0
    for n in range(20, 81):
        h = 1 << (4 * n)
        mass_lower = 0
        for j in range(5 * n, 6 * n):
            c = dyadic_count(j)
            s = dyadic_count(j + 4) - c
            assert 256 * (1 << j) < A * c * c * j <= 512 * (1 << j)
            assert c < s and 1024 * (1 << j) < A * s * s * (j + 4)
            b = dyadic_count(j + 1) - c
            cells = (1 << j) // h
            # Exact ceiling of the Cauchy--Schwarz lower bound.
            pairs_lower = -((-(b * b - b * cells)) // (2 * cells))
            mass_lower += min(h, n * pairs_lower)
            shell_tests += 1
        assert (512 * K) * mass_lower > n * h

    for ell in range(5, 13):
        lower = 1 << ell
        v = lower + (2 - lower) % 3
        u = (5 * v + 8) // 3
        assert lower <= v < v + 5 < u < u + 3 < 2 * lower
        assert core(u + 3) - core(u) == core(v + 5) - core(v)
        # The exact gap separation with common denominator 2^(u+5).
        numerator = (31 << (u - v - 2)) - 7
        assert 0 < numerator < (1 << (u + 3 - lower))

    print(f'{len(sums)} unordered pair sums, {len(gaps)} positive gaps, '
          f'{energy_tests} window tests, {shell_tests} dyadic shells, 8 explicit near-collisions')


if __name__ == '__main__':
    main()
