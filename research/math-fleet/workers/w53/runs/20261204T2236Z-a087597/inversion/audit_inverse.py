"""Independent digit-by-digit audit of the fixed nonnegative output families."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
import json
import sys

PRIME = 10007
BASE = 10**8


def square_tests(coefficients, leading, counts):
    constant = coefficients[0]
    if constant <= 0 or isqrt(constant)**2 != constant:
        return
    counts["square_constant_and_leading_nonzero"] += 1
    degree = len(coefficients) - 1
    initial = isqrt(constant)
    assert initial % PRIME != 0
    mod_root = [initial]
    inv = pow(2 * initial, -1, PRIME)
    for h in range(1, degree + 1):
        middle = sum(mod_root[i] * mod_root[h-i] for i in range(1, h))
        mod_root.append((coefficients[h] - middle) * inv % PRIME)
        if 2*h < degree or any(
            (sum(mod_root[i] * mod_root[n-i] for i in range(n-h, h+1))
             - (coefficients[n] if n<=degree else 0)) % PRIME
            for n in range(h+1, 2*h)
        ):
            continue
        counts["degree_passing_second_prime"] += 1
        root = [Fraction(initial)]
        for n in range(1, h+1):
            inner = sum(root[i] * root[n-i] for i in range(1,n))
            root.append((coefficients[n] - inner) / (2*root[0]))
        if not root[-1]:
            continue
        square = [sum(root[i] * root[n-i]
                      for i in range(max(0,n-h), min(h,n)+1)) for n in range(2*h+1)]
        if square[:-1] != [coefficients[n] if n <= degree else 0 for n in range(2*h)]:
            continue
        counts["degree_passing_exact_square_except_lead"] += 1
        ratio = (square[-1] - (coefficients[-1] if 2*h == degree else 0)) / (8*leading)
        if ratio <= 0:
            continue
        numerator, denominator = ratio.as_integer_ratio()
        while numerator % 10 == 0:
            numerator //= 10
        while denominator % 10 == 0:
            denominator //= 10
        if (numerator, denominator) == (1,1):
            counts["exact_decimal_top"] += 1


def inspect(terms, counts):
    # The width is far larger than any sampled coefficient of 10*T_f.
    index = sum(value * BASE**power for power, value in terms)
    target = index * (index+1) // 2
    degree = 2 * max(power for power, _ in terms)
    ten_target = 10 * target
    digits = []
    for power in range(degree + 1):
        ten_target, chunk = divmod(ten_target, BASE)
        assert chunk < BASE//10
        for j, symbol in enumerate(str(chunk)[::-1]):
            delta = int(symbol)
            if delta:
                # Position = power*k+j-1 in the unscaled output word.
                # The factor 80 makes this an integer even when j=0.
                weight = 8 * 10**j
                digits.append((power, delta, weight))
    assert ten_target == 0
    counts["indices"] += 1
    coefficients = [0] * (degree + 1)

    def walk(i, digit):
        if i == len(digits):
            if digit:
                square_tests(coefficients, digit, counts)
            return
        power, delta, weight = digits[i]
        for next_digit in (digit-delta, digit+delta):
            if 0 <= next_digit <= 9:
                increment = weight * (digit-next_digit)
                coefficients[power] += increment
                walk(i+1, next_digit)
                coefficients[power] -= increment

    for units in range(10):
        coefficients[0] = 9 - 8 * units
        walk(0, units)


def main():
    degree, bound = map(int, sys.argv[1:])
    counts = Counter()
    for lower, upper in combinations(range(1, degree+1), 2):
        for a, b, c in product(range(1,bound+1), range(1,bound+1), range(12)):
            inspect([(upper,a),(lower,b),(0,c)], counts)
    print(json.dumps({"degree":degree,"bound":bound,"prime":PRIME,"counts":dict(counts),
                      "exact_decimal_top":counts["exact_decimal_top"]}, indent=2))


if __name__ == "__main__":
    main()
