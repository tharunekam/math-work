"""Check the finite part of binary-valuation.md using exact integer arithmetic."""
from math import isqrt


limit = 2**16
prime = bytearray([1]) * limit
prime[:2] = bytes(2)
for p in range(2, isqrt(limit - 1) + 1):
    if prime[p]:
        prime[p * p::p] = bytes((limit - 1 - p * p) // p + 1)

small = []
numerator = denominator = 0
prime_digits = n = initial_digit_sum = 0
minimum_small = minimum_bound = None
checks_exact = checks_bound = 0
for x in range(1, limit):
    if prime[x]:
        prime_digits += x.bit_count()
        continue
    initial_digit_sum += n.bit_count()
    if x <= 64:
        for y in small:
            v = x + y
            numerator += (v & -v).bit_length() - 1
        denominator += n - n.bit_count()
        small.append(x)
        gap = numerator - denominator
        checks_exact += 1
        minimum_small = gap if minimum_small is None else min(minimum_small, gap)
    else:
        gap = initial_digit_sum - x + 2 + x.bit_count() - prime_digits
        checks_bound += 1
        minimum_bound = gap if minimum_bound is None else min(minimum_bound, gap)
    n += 1
    if gap < 0:
        raise ArithmeticError((n, x, gap))

print(f"Cutoffs 1 through 64: {checks_exact} exact checks, minimum gap {minimum_small}.")
print(f"Cutoffs 65 through {limit-1}: {checks_bound} lower-bound checks, minimum {minimum_bound}.")
