"""Independently check the finite parts of the A248125 argument, using Python 3."""

from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import json
from math import comb, isqrt


@lru_cache(maxsize=None)
def small_central_binomial(t):
    return comb(2 * t, t)


def primes_through(limit):
    """Euler's linear sieve gives each composite a unique least prime factor."""
    least = [0] * (limit + 1)
    primes = []
    for x in range(2, limit + 1):
        if least[x] == 0:
            least[x] = x
            primes.append(x)
        for p in primes:
            if p > least[x] or x * p > limit:
                break
            least[x * p] = p
    return primes


def vp_central(x, prime):
    numerator, denominator = 2 * x, x
    v = 0
    while numerator >= prime:
        numerator //= prime
        denominator //= prime
        v += numerator - 2 * denominator
    return v


def unrestricted(primes):
    paired = 0
    cases = []
    digest = sha256()
    for n in range(1, 396740):
        p = primes[bisect_right(primes, n)]
        q = primes[bisect_right(primes, (3 * p + 1) // 2)]
        m = p * q - n
        # Check divisibility by Legendre's factorial valuations directly,
        # independent of the paper's proposed sufficient digit inequalities.
        if m > 0 and all(vp_central(t, r) > 0 for t in (n, m) for r in (p, q)):
            paired += 1
            digest.update(f"{n} {p} {q}\n".encode())
        else:
            for m in range(1, 102):
                if (small_central_binomial(n) + small_central_binomial(m)) % (n + m) == 0:
                    cases.append((n, m))
                    digest.update(f"{n} direct {m}\n".encode())
                    break
            else:
                raise ArithmeticError(f"Missing unrestricted witness for {n}")
    return {"prime_pair_count": paired, "other_cases": cases, "sha256": digest.hexdigest()}


def strict(primes, limit):
    # Sweep only endpoints of intervals. A single prime's intervals are disjoint.
    deltas = defaultdict(int)
    deltas[67] = 0
    deltas[limit + 1] = 0
    for p in primes[1:bisect_right(primes, isqrt(2 * limit))]:
        for t in range((p + 1) // 2, min(p - 1, (limit - 1) // p) + 1):
            first = max(67, p * t + 1)
            after = min(limit + 1, p * t + (p + 1) // 2)
            if first < after:
                deltas[first] += 1
                deltas[after] -= 1
    missed = []
    count = 0
    last = 67
    for x in sorted(deltas):
        if count < 2:
            missed.extend(range(last, x))
        count += deltas[x]
        last = x
    if count != 0 or last != limit + 1:
        raise ArithmeticError("Endpoint sweep did not close")
    # Compare exact binomials evaluated by the standard library, without the
    # authors' recurrence. In particular, test every m at both exceptions.
    direct = sha256()
    exceptions = []
    for n in missed:
        bn = comb(2 * n, n)
        for m in range(1, n):
            if (bn + small_central_binomial(m)) % (n + m) == 0:
                direct.update(f"{n} {m}\n".encode())
                break
        else:
            exceptions.append(n)
            direct.update(f"{n} none\n".encode())
    if exceptions != [364, 408]:
        raise ArithmeticError(f"Unexpected exceptions: {exceptions}")
    return {"start": 67, "end": limit, "pair_certified": limit - 66 - len(missed),
            "directly_checked": len(missed), "largest_direct": max(missed),
            "exceptions": exceptions, "direct_cases_sha256": direct.hexdigest()}


if __name__ == "__main__":
    primes = primes_through(793480)
    print(json.dumps({"unrestricted": unrestricted(primes),
                      "strict": strict(primes, 10_000_000)}, indent=2))
