"""Verify finite CRT, interpolation, and local-atom claims for primorial windows.

Run with python3 -I check_moment_blocks.py. Only the standard library is used.
An occupancy histogram counts starts by their number of surviving sites.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd, isqrt, prod


@cache
def primes_through(limit):
    return tuple(
        n for n in range(2, limit + 1)
        if all(n % divisor for divisor in range(2, isqrt(n) + 1))
    )


def interpolation_coefficients(first, degree):
    return [
        (-1)**i * comb(first + i - 1, i) * comb(first + degree, degree - i)
        for i in range(degree + 1)
    ]


def check_interpolation():
    consecutive = 0
    dilated = 0
    for first in range(1, 81):
        for degree in range(15):
            coefficients = interpolation_coefficients(first, degree)
            largest = max(map(abs, coefficients))
            top = first + degree
            middle = factorial(degree // 2) * factorial(degree - degree // 2)
            assert largest * middle <= top**degree
            assert largest * factorial(degree) <= (2 * top)**degree
            for scale in (1, 2, 3, 5, 7):
                # Changing every node j to scale*j preserves evaluation at zero.
                nodes = [scale * j for j in range(first, top + 1)]
                for order in range(degree + 1):
                    value = sum(c * comb(j, order) for c, j in zip(coefficients, nodes))
                    assert value == int(order == 0)
                if scale == 1:
                    consecutive += 1
                else:
                    dilated += 1
    return consecutive, dilated


def window_counts(modulus, length):
    unit = [gcd(start, modulus) == 1 for start in range(modulus)]
    count = sum(unit[j % modulus] for j in range(length))
    counts = [0] * modulus
    for start in range(modulus):
        counts[start] = count
        count += unit[(start + length) % modulus] - unit[start]
    assert count == counts[0]
    return counts


def histogram(values):
    frequencies = Counter(values)
    return [frequencies[j] for j in range(max(frequencies) + 1)]


def prime_lift(hist, prime):
    """Coefficients of qG + (1-z)G' for an unnormalized occupancy polynomial G."""
    following = hist[1:] + [0]
    return [(prime - j) * n + (j + 1) * m for j, (n, m) in enumerate(zip(hist, following))]


def path_count(initial, chosen, hit_mask):
    ways = 1
    remaining = initial
    for index, prime in enumerate(chosen):
        if hit_mask & (1 << index):
            if remaining == 0:
                return 0
            ways *= remaining
            remaining -= 1
        else:
            ways *= prime - remaining
    return ways


def check_lower_bounds(length, modulus, chosen, old):
    degree = len(chosen)
    period = modulus * prod(chosen)
    mean = Fraction(sum(j * n for j, n in enumerate(old)), modulus)
    assert modulus % 2 == 0 and sum(old) == modulus and 1 <= degree <= mean / 4
    assert len(set(chosen)) == degree and gcd(modulus, prod(chosen)) == 1
    assert all(q in primes_through(length) and 4 * q > 3 * length for q in chosen)

    bin_mass = mean / (2 * length**2)
    peak = next(j for j, n in enumerate(old) if 2 * j >= mean and n >= bin_mass * modulus)
    assert peak - degree >= mean / 4 and peak <= (length + 1) // 2
    uniform_bound = bin_mass * (mean / (4 * length))**degree
    sharp_bound = bin_mass * Fraction(peak, 2 * length)**degree
    if length >= 11:
        assert 11 * peak <= 6 * length and 2 * degree <= peak
        for q in chosen:
            assert Fraction(peak - degree + 1, q) >= Fraction(peak, 2 * length)
            assert 1 - Fraction(peak, q) >= Fraction(peak, 2 * length)

    full = old
    for q in chosen:
        full = prime_lift(full, q)
    assert sum(full) == period
    for loss in range(degree + 1):
        # Prescribe exactly the first loss primes to hit and all later primes to miss.
        mask = (1 << loss) - 1
        mass = Fraction(old[peak] * path_count(peak, chosen, mask), period)
        assert Fraction(full[peak - loss], period) >= mass >= uniform_bound
        if length >= 11:
            assert mass >= sharp_bound

    middle = factorial(degree // 2) * factorial(degree - degree // 2)
    assert sharp_bound * middle / peak**degree == mean * middle / (2 * length**2 * (2 * length)**degree)
    return full, peak, sharp_bound, mean


def check_direct_lifts(length, modulus, chosen):
    period = modulus
    levels = [window_counts(period, length)]
    for q in chosen:
        period *= q
        levels.append(window_counts(period, length))
    old = histogram(levels[0])
    full, peak, bound, mean = check_lower_bounds(length, modulus, chosen, old)
    assert full == histogram(levels[-1])

    patterns = 1 << len(chosen)
    observed = [[0] * patterns for _ in range(modulus)]
    for start in range(period):
        old_start = start % modulus
        previous = levels[0][old_start]
        mask = 0
        for index, counts in enumerate(levels[1:]):
            current = counts[start % len(counts)]
            loss = previous - current
            assert loss in (0, 1)
            mask |= loss << index
            previous = current
        observed[old_start][mask] += 1
    for start, initial in enumerate(levels[0]):
        assert observed[start] == [path_count(initial, chosen, mask) for mask in range(patterns)]
    return period, modulus * patterns, full, peak, bound, mean


def check_direct_sweep():
    cases = Counter()
    starts = 0
    path_counts = 0
    for length in range(8, 46):
        candidates = [q for q in primes_through(length) if 4 * q > 3 * length]
        for modulus in range(2, 19, 2):
            phi = sum(gcd(a, modulus) == 1 for a in range(modulus))
            mean = Fraction(length * phi, modulus)
            for degree in range(1, min(3, len(candidates)) + 1):
                if 4 * degree > mean:
                    continue
                for chosen in combinations(candidates, degree):
                    product = prod(chosen)
                    if gcd(modulus, product) != 1 or modulus * product > 80000:
                        continue
                    total, checks, *_ = check_direct_lifts(length, modulus, chosen)
                    cases[degree] += 1
                    starts += total
                    path_counts += checks
    return cases, starts, path_counts


def check_integer_transfer():
    length, modulus, chosen, denominator = 32, 30030, (29,), 30030
    period, patterns, before, peak, bin_bound, mean = check_direct_lifts(length, modulus, chosen)
    degree = len(chosen)
    coefficients = interpolation_coefficients(peak - degree, degree)
    middle = factorial(degree // 2) * factorial(degree - degree // 2)
    ratio = denominator * mean * middle / (2 * length**2 * (2 * length)**degree)
    assert ratio == Fraction(45, 32) and denominator * bin_bound > max(map(abs, coefficients))
    assert period % denominator == 0
    threshold = period // denominator
    after = before.copy()
    after[0] += threshold
    for index, weight in enumerate(coefficients):
        after[peak - degree + index] -= threshold * weight
    assert min(after) >= 0 and sum(after) == period
    assert all(new > 0 for original, new in zip(before, after) if original > 0)
    assert before[0] == 0 and after[0] == threshold == 29
    assert [before[j] for j in (3, 4)] == [6696, 59800]
    assert [after[j] for j in (3, 4)] == [6580, 59887]
    for order in range(degree + 1):
        assert sum(comb(j, order) * (n - m) for j, (n, m) in enumerate(zip(after, before))) == 0
    return period, patterns, before[0], after[0], ratio


def trim(polynomial):
    while polynomial and polynomial[-1] == 0:
        polynomial.pop()
    return polynomial


def remainder(dividend, divisor):
    leftover = dividend.copy()
    while len(leftover) >= len(divisor):
        factor = Fraction(leftover[-1], divisor[-1])
        offset = len(leftover) - len(divisor)
        for i, coefficient in enumerate(divisor):
            leftover[i + offset] -= factor * coefficient
        trim(leftover)
    return leftover


def check_nonpositive_roots(polynomial):
    # Remove roots at zero. At -infinity and 0, Sturm variations count the
    # distinct negative roots. Subtracting the gcd degree handles repeated roots.
    positive_part = trim(polynomial.copy())
    assert positive_part
    while len(positive_part) > 1 and positive_part[0] == 0:
        positive_part = positive_part[1:]
    if len(positive_part) == 1:
        return
    derivative = [i * positive_part[i] for i in range(1, len(positive_part))]
    chain = [positive_part, derivative]
    while True:
        rest = remainder(chain[-2], chain[-1])
        if not rest:
            break
        chain.append([Fraction(-c, abs(rest[-1])) for c in rest])

    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(x != y for x, y in zip(signs, signs[1:]))

    left = variations(p[-1] * (-1)**(len(p) - 1) for p in chain)
    right = variations(p[0] for p in chain)
    assert left - right == len(positive_part) - len(chain[-1])


def check_root_examples():
    cases = [(17, 2, (13, 17)), (24, 6, (19, 23)), (32, 10, (29, 31)),
             (37, 2, (29, 31, 37)), (43, 6, (37, 41)), (41, 4, (31, 37, 41))]
    starts = 0
    conditional = 0
    for length, modulus, chosen in cases:
        old = window_counts(modulus, length)
        period = modulus
        for index, q in enumerate(chosen):
            period *= q
            new = window_counts(period, length)
            for start, initial in enumerate(old):
                expected = [0] * initial + [1]
                for r in chosen[:index + 1]:
                    expected = prime_lift(expected, r)
                actual = [0] * (initial + 1)
                for lift in range(start, period, modulus):
                    actual[new[lift]] += 1
                assert actual == expected
                check_nonpositive_roots(actual)
                conditional += 1
            starts += period
    synthetic = 0
    for degree in range(1, 10):
        for zeros in range(degree + 1):
            for kind in range(4):
                poly = [0] * zeros + [1]
                for j in range(degree - zeros):
                    constant, linear = 1 + j % (kind + 1), 1 + j % 2
                    poly = [constant*a + linear*b for a, b in zip(poly + [0], [0] + poly)]
                # The polynomial identity makes sense for every integer q > degree.
                for q in (degree + 1, degree + 3, 2 * degree + 7):
                    check_nonpositive_roots(prime_lift(poly, q))
                    synthetic += 1
    return starts, conditional, synthetic


def check_atoms(length):
    # With old modulus 2 and even length every start has k=length/2 survivors.
    # Use exact hit and miss multiplicities over the full product of the primes.
    initial = length // 2
    chosen = [q for q in primes_through(length) if 4 * q > 3 * length]
    by_loss = [1]
    for q in chosen:
        by_loss = [
            (q - initial + loss) * stay + (initial - loss + 1) * hit
            for loss, (stay, hit) in enumerate(zip(by_loss + [0], [0] + by_loss))
        ]
    period = prod(chosen)
    assert sum(by_loss) == period and min(by_loss) > 0
    first = sum(i * v for i, v in enumerate(by_loss))
    second = sum(i * i * v for i, v in enumerate(by_loss))
    var_num, var_den = second * period - first * first, period**2
    assert var_num * 99 * length >= 8 * initial * len(chosen) * var_den
    assert var_num * 3 * length <= 4 * initial * len(chosen) * var_den
    max_degree = var_num // (100 * var_den)
    assert max_degree >= 1
    tested = 0
    for degree in range(1, max_degree + 1):
        eligible = [i for i in range(len(by_loss)) if (i * period - first)**2 <= degree * var_num]
        assert eligible
        for i in eligible:
            # Stronger here than the theoretical e^(-e*d)/(k+1)^2.
            assert by_loss[i] * (initial + 1)**2 >= period
        tested += len(eligible)
    return len(chosen), max_degree, tested


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that every verification assertion is enabled.")
    consecutive, dilated = check_interpolation()
    print(f"Interpolation: {consecutive} consecutive systems and {dilated} dilated systems.")
    degrees, starts, patterns = check_direct_sweep()
    print(f"Direct CRT: {sum(degrees.values())} cases {dict(degrees)}, {starts} starts, {patterns} conditional pattern counts.")
    period, patterns, before, after, ratio = check_integer_transfer()
    print(f"Integer transfer: period {period}, {patterns} conditional pattern counts, empty starts {before} -> {after}, threshold {after}, uniform ratio {ratio}.")
    starts, conditional, synthetic = check_root_examples()
    print(f"Sturm: {starts} direct starts, {conditional} conditional polynomials, {synthetic} synthetic transforms.")
    total = 0
    for length in (20000, 40000, 60000):
        prime_count, degree, tested = check_atoms(length)
        total += tested
        print(f"Conditional atoms: X={length}, primes={prime_count}, maximal tested degree={degree}, {tested} atom comparisons.")
    print(f"All {total} large-law atom comparisons passed.")


if __name__ == "__main__":
    main()
