"""Integer/Fraction certificate for the middle dyadic range in the proof."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod
import json


def small_classes(p, width=32):
    fib = [0, 1]
    for _ in range(2, 2 * width):
        fib.append((fib[-1] + fib[-2]) % p)
    classes = defaultdict(int)
    for i in range(width):
        for j in range(width):
            r = (fib[2*i] + fib[2*j]**2) % p
            classes[r] |= 1 << (width*i+j)
    return list(classes.values())


def small_survival():
    primes = (3, 7, 47, 2207)
    a, b = 0, 1
    for _ in range(32):
        a, b = b, a+b
    assert prod(primes) == a and all(prime_trial(p) for p in primes)
    by_prime = [small_classes(p) for p in primes]
    all_points = (1 << 1024) - 1
    minimum = 1024
    cases = 0
    # If a residue never occurs, choosing any attained class only enlarges
    # its union. Thus it suffices to test attained classes.
    for a, b, c in product(*by_prime[:3]):
        live = all_points & ~(a | b | c)
        remaining = live.bit_count() - max((live & m).bit_count() for m in by_prime[3])
        minimum = min(minimum, remaining)
        cases += 1
    assert (minimum, cases) == (344, 651)
    return Fraction(minimum, 1024)


def upper_curve(h, scale=1 << 48):
    # Smallest integer z satisfying z/scale >= 20*h^(-4/3).
    lo, hi = 0, 20*scale
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**3 * h**4 >= (20*scale)**3:
            hi = mid
        else:
            lo = mid
    return Fraction(hi, scale)


def lucas_power_mod(level, modulus):
    # L_2=3, L_(2n)=L_n^2-2 when n is even.
    a = 3
    for _ in range(1, level):
        a = (a*a-2) % modulus
    return a


def prime_trial(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def layer(j):
    N, h = 1 << j, 1 << (j-1)
    elementary = Fraction(4, N)
    if j == 7:
        assert prime_trial(4481) and prime_trial(1087)
        assert 4481 * 1087 == 4870847
        L = 3
        for _ in range(4):
            L = L*L-2
        assert L == 4870847
        return elementary*2, {"j": j, "all_primes": [1087, 4481]}
    threshold = max(10000000, 8 * (1 << ((4*(j-1)+2)//3)))
    small = []
    for start in (h-1, N+1):
        for candidate in range(start, threshold+1, N):
            if any(candidate % p == 0 for p in (3, 5, 7)):
                continue
            if lucas_power_mod(j-2, candidate) == 0:
                small.append(candidate)
    # Possible composites in this upper list can only weaken the bound.
    # log2 L_(N/4) < 1+7N/40 follows from phi^10<128 and L_m<2 phi^m.
    exponent = threshold.bit_length() - 1
    large_count = (40 + 7*N) // (40*exponent)
    bigprime_density = min(elementary, upper_curve(h))
    contribution = elementary*len(small) + bigprime_density*large_count
    return contribution, {"j": j, "threshold": threshold, "possible_small": small,
                          "large_count_upper": large_count,
                          "large_density_upper": str(bigprime_density)}


if __name__ == "__main__":
    low = small_survival()
    finite = Fraction()
    output = []
    for j in range(7, 20):
        value, info = layer(j)
        finite += value
        output.append({**info, "density_upper": str(value)})
    tail = Fraction(1,36) + Fraction(384*22, 2**20)
    gap = low - finite - tail
    assert gap > Fraction(1, 100)
    print(json.dumps({"initial_survival": str(low), "finite_upper": str(finite),
                      "large_tail_upper": str(tail), "survival_lower": str(gap),
                      "layers": output}, indent=2))
