"""Check the Fermat-divisor obstruction to rank-two defect-one solutions."""
from fractions import Fraction
from itertools import combinations
from math import prod


def prime_factors(n):
    factors = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def main():
    possibilities = []
    for k in range(5):
        for chosen in combinations((5,17,257,65537),k):
            D = prod(chosen)
            phiD = prod(p-1 for p in chosen)
            odd = [q for q in prime_factors(3*D+1) if q != 2]
            for q in odd:
                assert q != 3
                L = (Fraction(1,3*(q-1)) if q%3 == 1
                     else Fraction(2*q+1,3*(q*q-1)))
                margin = Fraction(phiD,D)*(1-L) - Fraction(3*D+1,4*D)
                possibilities.append((margin,D,q))
            print(D, odd)
    assert len(possibilities) == 21
    least = min(possibilities)
    assert least == (Fraction(15808,50135805),5*17*65537,97)
    print("least positive margin",least)

    # Explicit proper divisors of 2^(2^j)+1 for j=5,...,13.
    divisors = (641,274177,59649589127497217,1238926361552897,2424833,
                45592577,319489,114689,2710954639361)
    for j,d in enumerate(divisors,5):
        assert 1 < d < 2**(2**j)+1
        assert pow(2,2**j,d) == d-1
    print("every required extra Fermat prime has index at least 14")


if __name__ == "__main__":
    main()
