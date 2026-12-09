"""Direct residue-count verification, independent of the digit-sum lower bound."""
from math import isqrt


def positive_nonprime(x):
    return x == 1 or any(x % d == 0 for d in range(2, isqrt(x) + 1))


limit = 65535
powers = [2**k for k in range(1, (2 * limit).bit_length())]
freq = [[0] * q for q in powers]
rows = num = den = 0
smallest = None
for x in range(1, limit + 1):
    if not positive_nonprime(x):
        continue
    for q, cells in zip(powers, freq):
        num += cells[-x % q]
        den += rows // q
        cells[x % q] += 1
    gap = num - den
    if gap < 0:
        raise ArithmeticError((x, rows + 1, num, den))
    smallest = gap if smallest is None else min(smallest, gap)
    rows += 1
    if x in (1, 64, 65, limit):
        print(f"X={x}: n={rows}, numerator={num}, denominator={den}, gap={gap}")
print(f"All {rows} nonprime cutoffs checked directly; minimum gap {smallest}.")
