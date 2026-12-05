"""Compare literal GF(2) polynomial root counts with the cubic norm formula."""
from math import gcd
from verify_periods import common_factor, divrem, square


def derivative(k):
    q = 1 << k
    # (1+X)(1+X^q)(1+X^(q^2)) + X^d + 1
    return sum(1 << e for e in (1, q, q+1, q*q, q*q+1, q*q+q))


cases = 0
for k in range(1, 9):
    f = derivative(k)
    x_power = 2
    for n in range(1, 97):
        x_power = divrem(square(x_power), f)[1]
        actual = common_factor(f, x_power ^ 2).bit_length() - 1
        g = gcd(n, k)
        q = 1 << g
        fixed = 2 if (n//g) % 3 else q*q + (-1)**g * q
        count = fixed + 2 * (k % 2 == 1 and n % 2 == 0)
        assert actual == count, (n, k, actual, count)
        cases += 1
print(f"{cases} exact counts verified for 1 <= k <= 8 and 1 <= n <= 96")
