"""Check the arithmetic in all-width-bound.md and all D(n) below one million."""
from array import array
from fractions import Fraction
from math import prod


def digits_product(n):
    return prod(map(int, str(n))) if n else 1


def cumulative_mass(digits):
    return sum(45 ** j for j in range(1, digits + 1))


def common_head(y):
    return sum(digits_product(y // q) for q in range(1, 100))


def direct_small_widths():
    limit = 10 ** 6
    sums = array('I', [0]) * limit
    for divisor in range(1, limit):
        weight = digits_product(divisor)
        if weight:
            for multiple in range(divisor, limit, divisor):
                sums[multiple] += weight
    maxima = []
    for digits in range(1, 7):
        lo, hi = 10 ** (digits - 1), 10 ** digits
        maximum = max(sums[lo:hi])
        first = sums.index(maximum, lo, hi)
        assert maximum < 9 ** (digits + 1)
        maxima.append((digits, first, maximum))
    return maxima


def main():
    heads = sorted(((common_head(y), y) for y in range(10, 100)), reverse=True)
    assert heads[:4] == [(352, 99), (337, 98), (321, 97), (312, 96)]
    for digits in range(5):
        assert cumulative_mass(digits) == sum(digits_product(v) for v in range(1, 10 ** digits))

    bounds = [45] + [352 * 9 ** (width - 2) + cumulative_mass(width - 2) for width in range(2, 6)]
    assert bounds == [45, 352, 3213, 30582, 349803]
    assert all(cap < 9 ** (width + 1) for width, cap in enumerate(bounds, 1))

    intervals = [(100, 200, 9 ** 4), (200, 400, 4 * 9 ** 3),
                 (400, 800, 2 * 9 ** 3), (800, 1000, 9 ** 3)]
    for low, high, cap in intervals:
        assert max(digits_product(v) for v in range(1, 999999 // low + 1)) <= cap
    middle = sum((high - low) * cap for low, high, cap in intervals)
    six = 352 * 9 ** 4 + middle + cumulative_mass(3)
    assert (middle, six, 9 ** 7 - six) == (1968300, 4370967, 412002)

    seven = Fraction(352, 81) + Fraction(325, 162) + Fraction(cumulative_mass(4), 9 ** 7)
    assert seven == Fraction(7683229, 1062882) < 9
    regular = Fraction(13, 2) * Fraction(5, 9) ** 2 / (1 - Fraction(5, 9))
    large = Fraction(352, 81) + regular + Fraction(cumulative_mass(4), 9 ** 8)
    assert regular == Fraction(325, 72)
    assert large == Fraction(342728149, 38263752)
    assert 9 - large == Fraction(1645619, 38263752)

    print('common head (sum, mantissa)', heads[:4])
    print('width 7 envelope', seven)
    print('width >= 8 envelope', large, 'exact gap', 9 - large)
    for digits, index, value in direct_small_widths():
        print('digits', digits, 'first maximum at', index, 'D(n)', value)


if __name__ == '__main__':
    main()
