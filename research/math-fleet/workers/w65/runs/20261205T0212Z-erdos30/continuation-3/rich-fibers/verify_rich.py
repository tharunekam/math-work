"""Independent finite checks for the Gold-power and integer-capacity formulas."""
from collections import Counter
from itertools import combinations
from math import gcd
import json
import random

from crosscheck import mul, power, prime_factors


def binary_field(q):
    factors = prime_factors(q - 1)
    for poly in range(q + 1, 2 * q, 2):
        if power(2, q - 1, poly) == 1 and all(
            power(2, (q - 1) // p, poly) != 1 for p in factors
        ):
            xs = [1]
            for _ in range(q - 2):
                xs.append(mul(xs[-1], 2, poly))
            assert len(set(xs)) == q - 1 and mul(xs[-1], 2, poly) == 1
            return poly
    raise ValueError(q)


def check_gold(b, n):
    q = b ** n
    poly = binary_field(q)
    sizes = Counter(power(x, b * b + 1, poly) ^ x for x in range(q))
    hist = Counter(sizes.values())
    hist[0] = q - len(sizes)
    assert set(hist) <= {0, 1, 2, b + 1}
    assert hist[b + 1] * b * (b * b - 1) == q - b
    assert sum(c * (c - 1) * (c - 2) * k for c, k in hist.items()) == q - b
    return {"b": b, "n": n, "q": q, "polynomial": hex(poly), "hist": dict(sorted(hist.items()))}


def unusual_capacity(rng, v, q, trial):
    # Generic dense pools make the positive part in inequality (3) nonzero.
    D, E = [set(rng.sample(range(v), q)) for _ in range(2)]
    if trial % 2 == 0:
        D = E = set(range(q))
    g = next(1 + k * (v // 3) for k in [1, 2] if gcd(1 + k * (v // 3), v) == 1)
    units = [1, 1, 1, 1] if trial % 3 == 0 else [1, g, 1, g]
    orders = [v // gcd(v, a - 1) for a in units]
    widths = [rng.randint(v // 2, 2 * v) for _ in units]
    starts = [rng.randint(-2 * v, 4 * v) for _ in units]
    signs = [rng.choice([-1, 1]) for _ in units]
    phases = [rng.randrange(v) for _ in units]
    candidates = []
    for j, (a, width, st, sgn, ph) in enumerate(zip(units, widths, starts, signs, phases)):
        pool = D if j < 2 else E
        label_by_residue = {(ph + sgn * a * x) % v: x for x in pool}
        candidates += [(j, x, label_by_residue[x % v]) for x in range(st, st + width)
                       if x % v in label_by_residue]
    rng.shuffle(candidates)
    used, distances = set(), set()
    labels = [set() for _ in units]
    for j, x, label in candidates:
        new = {abs(x - y) for y in used}
        if x not in used and not new & distances and len(new) == len(used):
            labels[j].add(label)
            distances.update(new)
            used.add(x)
    assert len(distances) == len(used) * (len(used) - 1) // 2
    lost = 2 * q - len(labels[0] | labels[1]) - len(labels[2] | labels[3])
    multiplicities = [(i, j, max(orders[i], orders[j])) for i in (0, 1) for j in (2, 3)]
    threshold = 2 * sum(m for _, _, m in multiplicities)
    corr = Counter((x - y) % v for x in D for y in E)
    surplus = sum(max(0, c - threshold) for c in corr.values())
    rounding = sum(m * max(0, widths[i] + widths[j] - 1 - 2 * v) for i, j, m in multiplicities)
    assert surplus <= q * lost + rounding
    W, T = max(widths), max(orders[:2]) + max(orders[2:])
    assert len(used) <= 2 * q - lost + (W - 1) // v + T * (1 + (2 * W - 2) // v)
    return surplus


def positive_witness():
    # Run without importing any generator or search code used by the positive-example authors.
    D = [1, 3, 6, 7, 24, 60, 82, 97, 107, 123, 131, 142, 162]
    xs = [0, 9, 28, 32, 40, 46, 53, 70, 73, 75, 109, 124, 125, 135]
    v = 168
    assert {(x - y) % v for x in D for y in D if x != y} == set(range(v)) - set(range(0, v, 14))
    windows, phases, units = [109, 28, 0, 40], [64, 76, 141, 72], [71, 145, 121, 97]
    coverage = []
    for st, ph, a in zip(windows, phases, units):
        support = {(a * d + ph) % v for d in D}
        coverage.append(sorted(x for x in xs if st <= x < st + 36 and x in support))
    assert set.union(*map(set, coverage)) == set(xs)
    assert len({y - x for x, y in combinations(xs, 2)}) == 91
    return dict(m=6, positive_distances=91, chart_coverage=coverage)


if __name__ == '__main__':
    rows = [check_gold(b, n) for b, n in ((4, 3), (8, 3), (8, 5), (16, 3), (32, 3))]
    rng = random.Random(64730)
    surpluses = [unusual_capacity(rng, v, q, j) for v, q in ((27, 24), (45, 35), (63, 54))
                 for j in range(150)]
    print(json.dumps(dict(normalized_polynomials=rows, physical_capacity_trials=len(surpluses),
                          positive_surplus_trials=sum(x > 0 for x in surpluses),
                          maximum_positive_surplus=max(surpluses), positive_example=positive_witness()), indent=2))
