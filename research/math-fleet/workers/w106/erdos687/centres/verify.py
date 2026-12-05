from itertools import combinations
from math import gcd, prod

checked = 0
for primes in [(2, 3, 5, 7), (2, 3, 5, 7, 11)]:
    P = prod(primes)
    for c in range(P):
        K = P // gcd(P, c)
        odd = [p for p in primes if p > 2 and K % p == 0]
        for q in odd:
            d = K // q
            assert any(gcd(c + d*t, P) == 1 for t in (-1, 1))
            checked += 1
        for r, p, q in combinations(odd, 3):
            d = K // (p*q)
            assert sum(gcd(c + d*t, P) == 1 for t in (-r, -1, 1, r)) >= 2
            checked += 1
print(f"{checked} centre/factor choices passed.")
