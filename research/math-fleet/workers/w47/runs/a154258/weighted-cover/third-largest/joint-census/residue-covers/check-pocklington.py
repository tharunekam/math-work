"""Verify recursively certified prime divisors with the Pocklington criterion."""
from functools import lru_cache
from math import gcd,isqrt


def verifier(certificates):
    @lru_cache(None)
    def checked(n):
        assert n >= 2
        row = certificates[str(n)]
        if row.get("small") is True:
            assert n <= 100_000_000
            assert all(n % d for d in range(2, isqrt(n) + 1))
            return True
        factored = 1
        seen = set()
        for prime, exponent, witness in row["factors"]:
            q, a = int(prime), int(witness)
            assert 2 <= q < n and q not in seen and checked(q)
            assert isinstance(exponent, int) and exponent > 0
            seen.add(q)
            factored *= q ** exponent
            assert (n - 1) % factored == 0
            assert pow(a, n-1, n) == 1
            assert gcd(pow(a, (n-1)//q, n) - 1, n) == 1
        assert factored * factored > n
        return True
    return checked
