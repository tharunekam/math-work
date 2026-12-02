"""Exact completion arithmetic for a sigma(x) = b x + c, for specified factors."""

from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache
from math import gcd, isqrt


@cache
def prime_by_trial_division(n: int) -> bool:
    """Prove primality by trial division. Intended only for moderate factors."""
    if n < 2 or n % 2 == 0:
        return n == 2
    for divisor in range(3, isqrt(n) + 1, 2):
        if n % divisor == 0:
            return False
    return True


def number_and_sigma(
    factors: tuple[tuple[int, int], ...], prime_test: Callable[[int], bool] = prime_by_trial_division
) -> tuple[int, int]:
    """The prime powers may appear in any order, but each base must be distinct."""
    value, sigma = 1, 1
    seen = set()
    for p, exponent in factors:
        if p in seen or exponent < 1 or not prime_test(p):
            raise ValueError("expected a factorization into distinct prime powers")
        value *= p ** exponent
        sigma *= (p ** (exponent + 1) - 1) // (p - 1)
        seen.add(p)
    return value, sigma


@dataclass(frozen=True)
class SigmaEquation:
    a: int
    b: int
    c: int

    def holds(self, value: int, sigma: int) -> bool:
        return self.a * sigma == self.b * value + self.c

    def at_coprime_prefix(self, value: int, sigma: int) -> "SigmaEquation":
        """Coefficients for a remaining factor coprime to the given prefix."""
        return SigmaEquation(self.a * sigma, self.b * value, self.c)

    def prime_quotient(self) -> int | None:
        """Return an integral possible prime. Validate primality and coprimality separately."""
        denominator = self.b - self.a
        numerator = self.a - self.c
        if denominator == 0:
            if numerator == 0:
                raise ValueError("all primes satisfy this residual equation")
            return None
        q, remainder = divmod(numerator, denominator)
        return q if remainder == 0 and q >= 2 else None

    def prime_power_exponent(self, q: int) -> int | None:
        """Given a prime q, recover the one possible exponent, if the equation determines it."""
        if q < 2:
            raise ValueError("the residual base must be a prime")
        numerator = self.a + self.c * (q - 1)
        denominator = self.a * q - self.b * (q - 1)
        if denominator == 0:
            if numerator == 0:
                raise ValueError("all positive exponents satisfy this residual equation")
            return None
        power, rem = divmod(numerator, denominator)
        if rem or power < q:
            return None
        exponent = 0
        while power % q == 0:
            power //= q
            exponent += 1
        return exponent if power == 1 else None

    def rectangle(self) -> tuple[int, int, int]:
        """A,B,H for the identity (Ap+B)(Aq+B)=H on distinct residual primes p,q."""
        A = self.a - self.b
        B = self.a
        C = self.a - self.c
        return A, B, B * B - A * C

    def pair_from_signed_divisor(self, d: int) -> tuple[int, int] | None:
        """Recover one integer pair from a supplied divisor; no factorization/search."""
        A, B, H = self.rectangle()
        if A == 0:
            raise ValueError("linear case: solve B*(p+q)=c-a")
        if H == 0:
            raise ValueError("zero product: at least one residual prime must equal -B/A")
        if not d or H % d:
            return None
        p, rem_p = divmod(d - B, A)
        q, rem_q = divmod(H // d - B, A)
        if rem_p or rem_q or min(p, q) < 2 or p == q:
            return None
        return p, q


def verify_coprime_completion(
    equation: SigmaEquation,
    prefix: tuple[tuple[int, int], ...],
    residual: tuple[tuple[int, int], ...],
) -> tuple[int, int]:
    """Verify in the residual equation and from the full, independently combined list."""
    M, S = number_and_sigma(prefix)
    x, sigma_x = number_and_sigma(residual)
    if gcd(M, x) != 1:
        raise ValueError("completion requires a residual coprime to the prefix")
    if not equation.at_coprime_prefix(M, S).holds(x, sigma_x):
        raise ValueError("residual fails the reduced equation")
    n, sigma_n = number_and_sigma(prefix + residual)
    if n != M * x or sigma_n != S * sigma_x or not equation.holds(n, sigma_n):
        raise ValueError("full factorization does not validate the original equation")
    return n, sigma_n


def verify_arbitrary_product(
    equation: SigmaEquation,
    factors_left: tuple[tuple[int, int], ...],
    factors_right: tuple[tuple[int, int], ...],
    prime_test: Callable[[int], bool] = prime_by_trial_division,
) -> tuple[int, int]:
    """Handle shared bases by adding their exponents before computing the divisor sum."""
    left, _ = number_and_sigma(factors_left, prime_test)
    right, _ = number_and_sigma(factors_right, prime_test)
    exponents = Counter(dict(factors_left))
    exponents.update(dict(factors_right))
    n, sigma = number_and_sigma(tuple(exponents.items()), prime_test)
    if n != left * right or not equation.holds(n, sigma):
        raise ValueError("full prime factorization fails the original equation")
    return n, sigma
