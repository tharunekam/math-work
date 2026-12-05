"""Cross-check the sparse sum and gap tests by complete small integer enumeration."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import gcd
from pathlib import Path
from random import Random
from exception_types import verify

def run():
    counts = Counter()
    total = accepted = 0
    for params in [(3, 2, 1, 0), (5, 2, 3, -2), (7, 3, 5, 17), (11, 2, 3, 121)]:
        for k in range(11):
            for marks in combinations(range(10), k):
                sums = [x + y for x, y in combinations_with_replacement(marks, 2)]
                ok, detail = verify(marks, *params)
                if ok != (len(sums) == len(set(sums))):
                    raise ValueError(('wrong verdict', params, marks))
                if ok:
                    accepted += 1
                else:
                    mode, left, right = detail
                    if not (set(left + right) <= set(marks) and sorted(left) != sorted(right) and (sum(left) == sum(right))):
                        raise ValueError(('invalid collision', detail))
                    counts[mode] += 1
                total += 1
    rng = Random(961515)
    tests = ones = occupied = 0
    for p, g in [(3, 2), (5, 2), (7, 3), (11, 2), (17, 3), (31, 3), (43, 3)]:
        M = p * (p - 1)
        units = [z for z in range(1, M) if gcd(z, M) == 1]
        powers = [pow(g, i, p) for i in range(p - 1)]
        if len(set(powers)) != p - 1:
            raise ValueError('invalid test generator')
        for _ in range(20):
            u, s = (rng.choice(units), rng.randrange(M))
            v = pow(u, -1, M)
            marks = []
            lift = [None] * p
            for i, A in enumerate(powers):
                if rng.random() < 0.8:
                    crt = i + (p - 1) * ((i - A) % p)
                    x = (u * crt - s) % M + M * rng.randrange(4)
                    marks.append(x)
                    lift[A] = x
            direct = {max(x, y) - min(x, y): (max(x, y), min(x, y)) for x, y in combinations(marks, 2)}
            if len(direct) != len(marks) * (len(marks) - 1) // 2:
                raise ValueError('the regular positive differences are not unique')
            for delta in range(1, 4 * M + 1):
                d = delta * v
                z = powers[d % (p - 1)]
                got = None
                if z == 1:
                    ones += 1
                else:
                    B = d * pow(z - 1, -1, p) % p
                    A = (B + d) % p
                    a, b = (lift[A], lift[B])
                    if a is not None and b is not None and (a == b + delta):
                        got = (a, b)
                if got != direct.get(delta):
                    raise ValueError(('wrong regular difference', p, u, s, delta, got, direct.get(delta)))
                occupied += got is not None
                tests += 1
    return {
        "all_small_sets": total,
        "accepted": accepted,
        "rejection_classes": dict(counts),
        "gap_queries": tests,
        "unit_ratio_queries": ones,
        "occupied_gap_queries": occupied,
        "checker_sha256": sha256(Path(__file__).with_name('exception_types.py').read_bytes()).hexdigest(),
        "controls_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True, indent=2))
