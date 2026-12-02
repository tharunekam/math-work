"""Direct full-grid enumeration for periods 12 and 24, independent of the solver."""
from itertools import product
import json
from math import gcd, isqrt


def direct_grid(period):
    values = [0, 1]
    while len(values) <= period + 1:
        values.append(2 * values[-1] + values[-2])
    content = gcd(values[period], values[period + 1] - 1)
    primes = []
    for q in range(3, content + 1, 2):
        if content % q == 0 and all(q % d for d in range(2, isqrt(q) + 1)):
            primes.append(q)
    result = []
    for parity in (0, 1):
        residuals = [values[s] + 2 * values[t] for s in range(period)
                     if (parity - s) % 2 == 1 for t in range(period)]
        minimum_misses = len(residuals)
        for chosen in product(*(range(q) for q in primes)):
            missed = sum(all(shift % q != r for q, r in zip(primes, chosen)) for shift in residuals)
            minimum_misses = min(minimum_misses, missed)
        assert minimum_misses > 0
        result.append({'period': period, 'parity': parity, 'primes': primes,
                       'grid_rows': len(residuals), 'minimum_unhit': minimum_misses})
    return result


if __name__ == '__main__':
    print(json.dumps(direct_grid(12) + direct_grid(24), indent=2))
