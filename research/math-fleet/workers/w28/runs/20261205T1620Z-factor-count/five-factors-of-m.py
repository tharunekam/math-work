"""Enumerate positive solutions of 4*phi(m) = 3*m+1 with at most five prime divisors."""
from functools import cache
from math import isqrt, prod


@cache
def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % j for j in range(3, isqrt(n)+1, 2))


def enumerate_solutions(size):
    solutions = set()
    nodes = [0] * (size+1)

    def extend(factors, d, A, remaining):
        nodes[len(factors)] += 1
        k = A - 3*d
        assert k > 0
        previous = factors[-1] if factors else 1
        if remaining == 0:
            if k == 1:
                solutions.add(factors)
            return
        if remaining == 1:
            q, remainder = divmod(A+1, k)
            if not remainder and q > previous and prime(q):
                assert A*(q-1) == 3*d*q + 1
                solutions.add(factors+(q,))
            return
        lower = max(previous+1, A//k+1)
        upper = remaining*A//k
        for p in range(lower, upper+1):
            if prime(p):
                extend(factors+(p,), d*p, A*(p-1), remaining-1)

    extend((), 1, 4, size)
    return sorted(solutions), nodes


if __name__ == '__main__':
    for size in range(6):
        solutions, nodes = enumerate_solutions(size)
        for factors in solutions:
            m = prod(factors)
            A = 4*prod(p-1 for p in factors)
            assert A == 3*m+1
            print(size, m, factors, A)
        print('size',size,'prefixes',nodes)
