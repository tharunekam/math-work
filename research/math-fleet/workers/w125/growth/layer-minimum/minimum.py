"""Return the exact least D(T(n)) over all triangular inputs of any given decimal length."""
import argparse
import math
import sys


def triangle(n):
    return n * (n + 1) // 2


def floor_index(x):
    return (math.isqrt(8 * x + 1) - 1) // 2


def digit_difference(x):
    digits = str(x)
    return int("".join(str(abs(int(a) - int(b))) for a, b in zip(digits, digits[1:])) or "0")


def minimize(digits):
    if digits < 1:
        raise ValueError("The decimal length must be positive")
    if digits == 1:
        return 0, [0, 1, 2, 3], 4
    first = floor_index(10 ** (digits - 1) - 1) + 1
    last = floor_index(10 ** digits - 1)
    left, right = (2, 3) if digits % 2 == 0 else (10, 11)
    repunit = (10 ** digits - 1) // 9
    candidates = set()
    for digit in range(1, 10):
        center = floor_index(digit * repunit)
        candidates.update(range(max(first, center - left), min(last, center + right) + 1))
    evaluated = [(digit_difference(triangle(n)), n) for n in sorted(candidates)]
    minimum = min(row[0] for row in evaluated)
    return minimum, [n for value, n in evaluated if value == minimum], len(candidates)


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser()
    parser.add_argument("digits", type=int)
    parser.add_argument("--check-small", action="store_true",
                        help="Independently check all triangular inputs with at most ten digits")
    args = parser.parse_args()
    if args.check_small:
        by_length = [[] for _ in range(11)]
        for n in range(floor_index(10**10 - 1) + 1):
            t = triangle(n)
            by_length[len(str(t))].append((digit_difference(t), n))
        for digits in range(1, 11):
            expected = min(d for d, _ in by_length[digits])
            inputs = [n for d, n in by_length[digits] if d == expected]
            minimum, attaining, _ = minimize(digits)
            if (minimum, attaining) != (expected, inputs):
                raise ValueError(f"Complete small-domain comparison failed at length {digits}")
        print("All minima and all ties agree with direct exhaustive search for lengths 1 through 10.")
    minimum, attaining, count = minimize(args.digits)
    print("Length:", args.digits)
    print("Candidate input indices checked:", count)
    print("Minimum adjacent-digit transform:", minimum)
    print("All attaining input indices:", *attaining)


if __name__ == "__main__":
    main()
