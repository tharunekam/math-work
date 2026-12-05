"""Independently enumerate the finite decimal bounds used in the two A093811 steps."""
from fractions import Fraction
from math import prod


def weight(value):
    return prod(map(int, str(value))) if value else 1


def head_mass(mantissa):
    cuts = [10]
    for exponent in (1, 2):
        last = max(v for v in range(101) if v * v <= 10**exponent * mantissa)
        cuts.append(last)
    cuts.append(100)
    assert cuts == sorted(cuts)
    total = Fraction()
    used = 0
    for exponent, (lo, hi) in enumerate(zip(cuts, cuts[1:]), 1):
        if lo == hi:
            continue
        assert hi**2 <= 10**exponent * mantissa
        scale = 10 ** (exponent + 1)
        lower = mantissa * scale // hi
        quotient, remainder = divmod((mantissa + 1) * scale, lo)
        upper = quotient + bool(remainder)
        assert 0 < lower <= upper < 100000
        total += Fraction(sum(map(weight, range(lower, upper + 1))), 45**2 * 9**exponent)
        used += 1
    return total, used


def verify():
    masses = {y: head_mass(y) for y in range(10, 100)}
    top = max(m for m, _ in masses.values())
    assert top == Fraction(4723, 729)
    assert [y for y, (m, _) in masses.items() if m == top] == [99]
    assert sum(groups for _, groups in masses.values()) == 267
    assert top < Fraction(13, 2)

    ratio = Fraction(5, 9)
    from_nine = Fraction(13, 2) * ratio**9 / (1 - ratio)
    margin = Fraction(81, 1000) - from_nine - Fraction(1, 1000)
    assert from_nine == Fraction(25390625, 344373768)
    assert margin == Fraction(53981911, 8609344200)
    assert 1000 * 100000 * 9**5 < 9**18

    caps = sum(max(weight(v) for v in range(100) if v * q < 100) for q in range(1, 100))
    assert caps == 385
    from_two = Fraction(13, 2) * ratio**2 / (1 - ratio)
    assert from_two == Fraction(325, 72)
    assert 12 - (5 + from_two + 1) == Fraction(107, 72)
    assert 4 * 9**18 - 3 * 10**7 * 9**7 == 600235052117996484
    assert 9**17 - 100000 * 9**5 == 16677175794766569
    print(f"90 mantissas, 267 nonempty groups, maximum {top} at y=99")
    print(f"Large-cofactor margin {margin}. Small-cofactor cap {caps}.")
    print(f"Earlier-decades geometric coefficient {from_two}.")


if __name__ == "__main__":
    verify()
