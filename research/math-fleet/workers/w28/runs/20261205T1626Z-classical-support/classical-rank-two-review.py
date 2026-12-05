"""Independent exact arithmetic for the two-base 2*phi(n)=n+1 review."""
from fractions import Fraction as F
from math import gcd, prod


def prime_divisors(n):
    divisors = []
    trial = 2
    while trial * trial <= n:
        if n % trial == 0:
            divisors.append(trial)
            while n % trial == 0:
                n //= trial
        trial += 1
    if n > 1:
        divisors.append(n)
    return divisors


def totient(n):
    value = n
    for p in prime_divisors(n):
        value = value // p * (p - 1)
    return value


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def main():
    rectangle = sorted(1 + 2**a * 3**b for a in range(1, 5) for b in range(1, 4))
    primes = [p for p in rectangle if prime_divisors(p) == [p]]
    require(primes == [7, 13, 19, 37, 73, 109, 433], "rectangle primes")
    tail = (F(1, 2**4) + F(1, 3**3)) / 2
    q3 = F(3, 4) * prod(F(p - 1, p) for p in primes) * (1 - tail)
    large_q = F(3, 4) * (1 - F(1, 5 - 1))
    threshold = F(76, 2 * 75)
    require(q3 > threshold and large_q > threshold, "Euler margins")
    small = [n for n in range(1, 75) if n % 3 and
             2 * sum(gcd(j, n) == 1 for j in range(1, n + 1)) == n + 1]
    require(small == [1], "small 3-free solutions")
    # Exhaustiveness in this branch is the supplied theorem about m.
    ms = [1, 5, 85, 21845, 1431655765]
    witnesses = small + [3 * m for m in ms]
    require(witnesses == [1, 3, 15, 255, 65535, 4294967295], "witness list")
    for n in witnesses:
        require(2 * totient(n) == n + 1 and prime_divisors(n + 1) == [2], "witness")
    print("rectangle primes", primes, "tail", tail)
    print("q=3 lower", q3, "q>=5 lower", large_q, "threshold", threshold)
    print("small 3-free solutions", small, "all witnesses", witnesses)


if __name__ == "__main__":
    main()
