"""Verify the three modular witnesses and their factored Lucas certificates."""

from math import isqrt, prod


CASES = [
    (2657, 2657, 28238597, 2, [(2, 2), (2657, 2)]),
    (2657, 3761, 365782930109, 3, [(2, 2), (2657, 1), (3761, 1), (9151, 1)]),
    (3761, 3761, 10579701800741, 3, [(2, 2), (5, 1), (3761, 2), (37397, 1)]),
]


def trial_prime(n):
    if n < 3 or n % 2 == 0:
        return n == 2
    return all(n % r for r in range(3, isqrt(n) + 1, 2))


for p, r, q, base, factors in CASES:
    d = p * r
    assert trial_prime(p) and trial_prime(r)
    assert q not in (2, 5, 23, 41, 53, 97)
    assert all(trial_prime(f) for f, _ in factors)
    assert prod(f**e for f, e in factors) == q - 1
    assert pow(base, q - 1, q) == 1
    assert all(pow(base, (q - 1) // f, q) != 1 for f, _ in factors)
    assert pow(2, 2 * d, q) == q - 1
    assert q % 3 == 2
    print(f"{p}*{r} = {d}: q = {q}, 2^(2d) mod q = {q-1}, (q+1)/3 = {(q+1)//3}")
