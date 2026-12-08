"""Check the strict exponent window and a common base for each small prime."""
import json
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check(q):
    for g in range(1, q):
        orbit = [1]
        while True:
            nxt = orbit[-1] * g % q
            if nxt == 1:
                break
            orbit.append(nxt)
        if len(orbit) == q - 1:
            break
    else:
        raise AssertionError(q)
    digits = {}
    for e in range(q + 1, 2 * q):
        residue = pow(g, e, q)
        assert residue and residue not in digits
        digits[residue] = e
    assert set(digits) == set(range(1, q))
    for a, e in digits.items():
        n = orbit.index(a * pow(pow(g, q + 1, q), -1, q) % q)
        assert e == q + 1 + n % (q - 1)
    return g, len(digits)


if __name__ == "__main__":
    qs = [q for q in range(2, 1025) if prime(q)]
    data = {q: check(q) for q in qs}
    print(json.dumps({"cutoff": 1024, "primes": len(qs),
                      "checked_nonzero_residues": sum(c for g, c in data.values()),
                      "first_prime": [qs[0], *data[qs[0]]],
                      "last_prime": [qs[-1], *data[qs[-1]]]}, indent=2))
