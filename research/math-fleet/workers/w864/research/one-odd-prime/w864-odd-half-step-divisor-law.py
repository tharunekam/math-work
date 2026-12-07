"""Check the exceptional factorization and finite samples of the divisor law."""
from math import gcd, isqrt, lcm


def prime_factors(value):
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            value //= divisor
            factors.append(divisor)
        divisor += 1
    if value > 1:
        factors.append(value)
    return factors


def positive_divisors(factors):
    divisors = {1}
    for p in factors:
        divisors.update(p * d for d in tuple(divisors))
    return sorted(divisors)


def jacobi(numerator, denominator):
    assert denominator > 0 and denominator % 2 and gcd(numerator, denominator) == 1
    sign = 1
    for prime in prime_factors(denominator):
        euler = pow(numerator, (prime - 1) // 2, prime)
        assert euler in (1, prime - 1)
        if euler != 1:
            sign = -sign
    return sign


def main():
    exceptional = 32**4 + 1
    assert prime_factors(exceptional) == [17, 61681]
    assert prime_factors(61681) == [61681] and isqrt(61681) == 248
    pairs = []
    for x in range(1, 64, 2):
        d = 1 + 16*x
        e, remainder = divmod(exceptional, d)
        if remainder:
            continue
        y, remainder = divmod(e - 1, 16)
        if remainder == 0 and x <= y and y % 2:
            pairs.append([x, y])
    assert pairs == [[1, 3855]]
    print("exceptional_factors", prime_factors(exceptional))
    print("exceptional_pairs", pairs)

    mixed = prime_factors(44**4 + 1)
    assert mixed == [41, 113, 809]
    assert (41*809) % 16 == 1 and jacobi(41*809, 11) == 1
    assert (41*113) % 16 == 9 and jacobi(41*113, 11) == -1
    print("mixed_positive_control", mixed, 41*809, 41*113)

    small_exceptions = []
    small_primes = []
    for ell in range(2, 41):
        if prime_factors(ell) != [ell]:
            continue
        value = (16*ell)**4 + 1
        factors = prime_factors(value)
        if len(factors) == 1:
            small_primes.append(ell)
            continue
        exponent = 1
        for p in set(factors):
            exponent = lcm(exponent, (p-1)*p**(factors.count(p)-1))
        if gcd(value-1, exponent) != gcd(65536, exponent):
            small_exceptions.append((ell, value, factors, exponent))
    assert small_primes == [3, 5, 17]
    assert small_exceptions == [(7, 157351937, [3361, 46817], 702240)]
    _, value, _, exponent = small_exceptions[0]
    assert (gcd(value-1,exponent), gcd(65536,exponent)) == (224, 32)
    assert (pow(287,value-1,value),pow(287,65536,value)) == (1, 88511200)
    assert (pow(3,value-1,value),pow(3,65536,value)) == (51235792, 56309227)
    print("prime_values_at_ell_through_40", small_primes)
    print("unique_composite_universal_base_exception", small_exceptions[0])
    print("orders_divide_for_the_two_congruences", 224, 32)
    print("separating_base_287", 1, 88511200)
    print("base_3", 51235792, 56309227)

    checked = 0
    for k in range(2, 401, 2):
        m = k
        while m % 2 == 0:
            m //= 2
        for d in positive_divisors(prime_factors(k**4 + 1)):
            assert d % 8 == 1
            assert jacobi(d, m) == (-1)**((d - 1)//8)
            if d % m == 1 % m:
                assert d % 16 == 1
            checked += 1
    print("all_divisors_checked_for_even_k_through_400", checked)


if __name__ == "__main__":
    main()
