"""Check the phase variance with integer arithmetic on complete finite Bose groups."""

import json
from collections import Counter
from math import gcd
from random import Random

from crosscheck import table


def verify(degree):
    q = 2 ** degree
    period = q * q - 1
    points, _ = table(degree)
    rng = Random(87 + q)
    phases = [
        [],
        [1],
        list(range(q + 3)),
        list(range(0, period, q + 1)),
        rng.sample(range(period), q - 1),
        rng.sample(range(period), 2 * q),
    ]
    units = [u for u in [1, 5, 7, 11, 13, 17, 65] if gcd(u, period) == 1]
    for unit in units:
        counts = [0] * period
        for x in points:
            for y in points:
                counts[(x - unit * y) % period] += 1
        for S in phases:
            L = len(S)
            by_class = Counter(s % (q + 1) for s in S)
            ts = [sum(counts[(t + s) % period] for s in S) for t in range(period)]
            assert sum(ts) == L * q * q
            observed = period * sum(v * v for v in ts) - (L * q * q) ** 2
            predicted = period * (q * q * L - (q + 1) * sum(v * v for v in by_class.values())) - L * L
            assert observed == predicted
            if S == phases[3]:
                assert Counter(ts) == {q: q - 1, q - 1: q * (q - 1)}
    return {"q": q, "units": units, "phase_sets": len(phases), "shifts_per_case": period}


if __name__ == "__main__":
    print(json.dumps([verify(d) for d in [3, 4, 5, 6]], indent=2))
