"""Exact comparisons for the three-pair upper endpoint theorem."""

from fractions import Fraction
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def triangular(n):
    return n * (n - 1) // 2


def balanced_bound(k):
    size = k + 2
    r = 5 * k // 8 + 1
    smaller, larger_count = divmod(size, 4)
    enclosing_sets = comb((24 * k + 4) // 5, size)
    local_choices = comb(5 * smaller, r) ** (4 - larger_count)
    local_choices *= comb(5 * (smaller + 1), r) ** larger_count
    return Fraction(enclosing_sets * local_choices, comb(6 * k, r) ** 3)


def check_large_bound():
    # Raising the exponential base to its 40th power clears every exponent.
    base_40 = (
        Fraction(24, 19) ** 192 * Fraction(19, 5) ** 40 * 2**200
        * Fraction(43, 48) ** 720 * Fraction(5, 43) ** 75
    )
    constant = Fraction(24, 19) * Fraction(19, 5) ** 2 * 2**10 * Fraction(43, 5) ** 3
    require(base_40 < Fraction(11, 12) ** 40, "exponential rate")
    require(constant < 12_000_000, "constant factor")
    cutoff = 480
    value = 12_000_000 * (6 * cutoff + 1) ** 3 * Fraction(11, 12) ** cutoff
    require(value < Fraction(1, 4), "large-order starting bound")
    ratio = Fraction(11, 12) * Fraction(6 * cutoff + 7, 6 * cutoff + 1) ** 3
    require(ratio < 1, "large-order successive ratio")


def target_counts(low, high):
    extended = original = 0
    k = 54
    while triangular(k - 1) + 5 <= high:
        def count(first, last):
            return max(0, min(last, high) - max(first, low) + 1)

        extended += count(triangular(k - 1) + 5, triangular(k + 2) - 3 * (5 * k // 8) + 1)
        original += count(triangular(k - 1) + 6, triangular(k) - 1)
        k += 3
    return extended, original


def main():
    bounds = [(balanced_bound(k), k) for k in range(54, 480, 3)]
    greatest, maximizing_order = max(bounds)
    require(len(bounds) == 142 and greatest < Fraction(271, 1000), "finite binomial bounds")
    require(maximizing_order == 54, "maximizing finite order")
    check_large_bound()
    extended, original = target_counts(3021, 489999)
    print(f"finite_orders={len(bounds)} maximum_at={maximizing_order} maximum_below=271/1000")
    print("large_order_cutoff=480 initial_bound_below=1/4 successive_ratio_below=1")
    print(f"targets_in_3021_489999={extended} original_family={original} extra={extended-original}")


if __name__ == "__main__":
    main()
