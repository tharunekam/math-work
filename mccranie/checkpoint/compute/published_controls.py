"""Only the two published, even-index examples in Alekseyev (2026), section 5.2."""

from math import prod

from prime_completion import SigmaEquation, number_and_sigma, verify_coprime_completion


def factored(primes):
    return tuple((p, 1) for p in primes)


PUBLISHED = (
    ((2791, 411409, 41166127), 47268697363953913),
    ((5237, 6173, 128669, 44881723181837), 186690534609915040044368953),
)


def main():
    k = 2772
    equation = SigmaEquation(k, k + 1, k - 1)
    for primes, expected in PUBLISHED:
        prefix = factored(primes[:-1])
        M, S = number_and_sigma(prefix)
        reduced = equation.at_coprime_prefix(M, S)
        quotient = reduced.prime_quotient()
        assert quotient == primes[-1]
        n, sigma_n = verify_coprime_completion(equation, prefix, factored([quotient]))
        assert n == expected
        # Enumerate the 8 or 16 actual divisors directly as a separate sigma check.
        divisors = [1]
        for prime in primes:
            divisors += [divisor * prime for divisor in divisors]
        assert len(set(divisors)) == 2 ** len(primes)
        assert sum(divisors) == sigma_n
        assert n - 1 == k * (sum(divisors) - n - 1)
        print(f"n={n} sigma={sigma_n} numerator={reduced.a-reduced.c} "
              f"denominator={reduced.b-reduced.a} q={quotient}")

        p, q = primes[-2:]
        M, S = number_and_sigma(factored(primes[:-2]))
        reduced = equation.at_coprime_prefix(M, S)
        A, B, H = reduced.rectangle()
        d, cofactor = A * p + B, A * q + B
        assert d * cofactor == H
        assert reduced.pair_from_signed_divisor(d) == (p, q)
        assert reduced.pair_from_signed_divisor(cofactor) == (q, p)
        assert verify_coprime_completion(
            equation, factored(primes[:-2]), factored([p, q])
        ) == (n, sigma_n)
        print(f"two-prime A={A} B={B} H={H} d={d} H/d={cofactor} p={p} q={q}")
        # The arbitrary position of the residual primes is deliberate.
        for i, prime in enumerate(primes):
            other = primes[:i] + primes[i + 1:]
            assert verify_coprime_completion(
                equation, factored(other), factored([prime])
            ) == (n, sigma_n)
            M, S = number_and_sigma(factored(other))
            assert equation.at_coprime_prefix(M, S).prime_quotient() == prime
        print(f"verified all {len(primes)} choices of a residual prime; "
              f"{len(divisors)} independently summed divisors")
        assert prod(primes) == n


if __name__ == "__main__":
    main()
