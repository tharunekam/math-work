"""Exact finite construction from FiniteRoundedResidueFilter.md (standard library)."""
from fractions import Fraction
from itertools import combinations_with_replacement


def bit_scale(n):
    """2 + ceil(log_2(n)) for n >= 1."""
    return 2 + (n - 1).bit_length()


def ordinary_b3(row):
    seen = set()
    for x, y, z in combinations_with_replacement(row, 3):
        total = x + y + z
        if total in seen:
            return False
        seen.add(total)
    return True


def quotas(row, constant):
    """Test every prefix, every interval, every admissible modulus and every residue."""
    horizon = len(row)
    power = constant**6
    for modulus in range(1, horizon + 1):
        mod_cost = power * modulus**7
        for start in range(horizon):
            counts = [0] * modulus
            for stop in range(start + 1, horizon + 1):
                counts[row[stop - 1] % modulus] += 1
                length = stop - start
                deviation = max(length - modulus * min(counts), modulus * max(counts) - length)
                weighted = deviation**6
                # The bound is nondecreasing in the outer horizon N.
                # N=max(stop,modulus) is its most restrictive admissible value.
                outer = max(stop, modulus)
                if weighted > mod_cost * outer * length**2 * bit_scale(outer)**12:
                    return False
                if start == 0 and modulus <= stop:
                    if weighted > mod_cost * stop**3 * bit_scale(stop)**9:
                        return False
    return True


def slope_cells(row, delta):
    """Yield one interior rational of bounded denominator per constant-floor cell."""
    upper = 3 + delta
    points = {Fraction(3), upper}
    for site in row:
        if site == 0:
            continue
        top = upper * site
        for k in range(3 * site + 1, -(-top.numerator // top.denominator)):
            points.add(Fraction(k, site))
    points = sorted(points)
    for left, right in zip(points, points[1:]):
        yield Fraction(left.numerator + right.numerator, left.denominator + right.denominator)


def transform(row, delta=Fraction(1)):
    """Return the exact slope and its finite congruence-filtered B3 image."""
    row = tuple(row)
    delta = Fraction(delta)
    if not 0 < delta <= 1:
        raise ValueError("delta must be rational in (0,1]")
    if any(type(x) is not int or x < 0 for x in row):
        raise ValueError("sites must be nonnegative integers")
    if any(x >= y for x, y in zip(row, row[1:])) or not ordinary_b3(row):
        raise ValueError("input must be strictly increasing and ordinary B3")
    constant = 10**6 * (1 + (delta.denominator + delta.numerator - 1) // delta.numerator)
    for alpha in slope_cells(row, delta):
        image = tuple(alpha.numerator * x // alpha.denominator for x in row)
        if quotas(image, constant):
            return alpha, image
    raise ArithmeticError("no passing cell, contrary to the finite metric bound")


if __name__ == "__main__":
    from math import comb
    from itertools import product

    def literal_quotas(row, constant):
        for outer in range(1, len(row) + 1):
            for q in range(1, outer + 1):
                for r in range(q):
                    for left in range(outer):
                        count = 0
                        for right in range(left + 1, outer + 1):
                            count += row[right - 1] % q == r
                            size = right - left
                            cost = abs(q * count - size)**6
                            if cost > constant**6 * outer * size**2 * q**7 * bit_scale(outer)**12:
                                return False
                            if left == 0 and right == outer:
                                if cost > constant**6 * outer**3 * q**7 * bit_scale(outer)**9:
                                    return False
        return True

    seeds = [(), (0,), (1,), (0, 1, 4), (0, 2, 7)]
    greedy = [0]
    candidate = 1
    while len(greedy) < 10:
        if ordinary_b3(greedy + [candidate]):
            greedy.append(candidate)
        candidate += 1
    seeds.append(tuple(greedy))
    cells_checked = 0
    for seed in seeds:
        assert ordinary_b3(seed)
        for delta in (Fraction(1), Fraction(1, 3), Fraction(2, 7)):
            alpha, image = transform(seed, delta)
            bound = 2 * max(1, max(seed, default=0), (3 + delta).denominator)
            assert 3 < alpha < 3 + delta and alpha.denominator <= bound
            assert ordinary_b3(image)
            for test in slope_cells(seed, delta):
                xs = [test.numerator * x // test.denominator for x in seed]
                assert ordinary_b3(xs) and test.denominator <= bound
                cells_checked += 1
    assert not quotas((0, 2, 4), 0)
    assert not ordinary_b3((0, 1, 2))
    profiles = 0
    for row in product(range(3), repeat=4):
        for c in (0, Fraction(1, 75), Fraction(1, 32), Fraction(1, 16), 1):
            assert quotas(row, c) == literal_quotas(row, c)
            profiles += 1
    print(f"inputs={len(seeds)} rational intervals=3 cells={cells_checked} "
          f"greedy-size={len(greedy)} distinct-triples={comb(len(greedy)+2,3)} "
          f"quota-crosschecks={profiles}")
