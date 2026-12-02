"""Independently check the published June 2026 Violette example for k=2."""

from functools import cache
from math import gcd, prod

from prime_completion import (
    SigmaEquation, number_and_sigma, prime_by_trial_division, verify_arbitrary_product
)


# Direct factorization of p - 1. Its listed prime factors are small enough for trial division.
PREDECESSORS = {
    129140227: (2, 3, 3, 19, 107, 3529),
    256572153302107: (2, 3, 991, 1931, 22346131),
    225205396855537107298933866373: (2, 2, 3, 894301, 137002507849, 153174091919),
}


@cache
def check_control_prime(p: int) -> bool:
    if p not in PREDECESSORS:
        return prime_by_trial_division(p)
    factors = PREDECESSORS[p]
    if prod(factors) != p - 1 or not all(prime_by_trial_division(q) for q in factors):
        return False
    # A residue of order p-1 forces primality. Check against every prime divisor of p-1.
    for g in range(2, 100):
        if pow(g, p - 1, p) != 1:
            continue
        if all(gcd(pow(g, (p - 1) // q, p) - 1, p) == 1 for q in set(factors)):
            print(f"Lucas certificate p={p} g={g} factors(p-1)={factors}")
            return True
    raise ValueError("no primality certificate established")


def main():
    equation = SigmaEquation(2, 3, 1)
    others = tuple((p, 1) for p in PREDECESSORS)
    M, S = number_and_sigma(others, check_control_prime)
    reduced = equation.at_coprime_prefix(M, S)
    q = 3
    assert (reduced.a - reduced.c) % q == 0
    e = reduced.prime_power_exponent(q)
    assert e == 16
    recovered_power = (reduced.a + reduced.c * (q - 1)) // (reduced.a * q - reduced.b * (q - 1))
    assert recovered_power == q ** e
    n, sigma = verify_arbitrary_product(equation, others, ((q, e),), check_control_prime)
    # Force a shared prime across the partition to test the general product evaluator.
    assert verify_arbitrary_product(
        equation, others + ((q, 15),), ((q, 1),), check_control_prime
    ) == (n, sigma)
    print(f"q={q} exponent={e} power={recovered_power} n={n} sigma={sigma}")
    # Independent cross-check listing all 136 divisors as products of allowed powers.
    divisors = [q**j for j in range(e + 1)]
    for p in PREDECESSORS:
        divisors += [p * d for d in divisors]
    assert len(set(divisors)) == 136 and sum(divisors) == sigma
    assert n - 1 == 2 * (sum(divisors) - n - 1)
    print("verified 136 divisors and independently recombined the repeated base")


if __name__ == "__main__":
    main()
