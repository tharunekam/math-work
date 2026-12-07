"""Compare the beta suffix kernel with the physical first-event recursion."""

from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod
import sys


def beta(x, b):
    return factorial(b - 1) / prod(x + i for i in range(b))


def suffix_kernel(m, k, j, alive, a):
    b, g, alpha = k - j, m - k, 1 - a
    norm = factorial(b + g - 1) // (factorial(b - 1) * factorial(g - 1))
    x = g / alpha
    return norm * sum(
        comb(alive, d) * (a / alpha) ** d
        * (beta(x, b + d) - a * beta(x + 1, b + d))
        for d in range(alive + 1)
    ) / alpha ** (b + 1)


def physical_suffix(m, k, j, alive, a):
    @cache
    def first_event(stage, q):
        horizon = m - stage
        arrival = Q(1) if stage == k else first_event(stage + 1, q + 1)
        death = q * first_event(stage, q - 1) if q else 0
        return (horizon * arrival + death) / (horizon + (1 - a) * q)

    return first_event(j + 1, alive + 1)


def main():
    cases = 0
    flat_cases = 0
    for k in range(1, 8):
        for m in range(k + 1, k + 5):
            for j in range(k):
                for alive in range(j + 1):
                    for a in (Q(-2, 3), Q(0), Q(3, 8)):
                        value = suffix_kernel(m, k, j, alive, a)
                        assert value == physical_suffix(m, k, j, alive, a)
                        cases += 1
                        if j == 0:
                            g = m - k
                            assert value == prod((g + s) / (g + (1 - a) * s)
                                                 for s in range(1, k + 1))
                            flat_cases += 1
    print(f"Python {sys.version.split()[0]}; fractions.Fraction")
    print(f"first-event comparisons {cases}; all-flat product comparisons {flat_cases}")


if __name__ == "__main__":
    main()
