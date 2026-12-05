"""Exact minimax window masses for the finite totient Euler law (standard library)."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod

SCALES = (6, 7, 8)
BINS = tuple(range(-4, 4))
LEFT, RIGHT = Fraction(5, 8), Fraction(7, 8)


def prime_cutoff(k):
    p = 1
    while (p + 1) ** 43 <= 2 ** (30 * k):
        p += 1
    return p


def atoms_for(k):
    cutoff = prime_cutoff(k)
    primes = [p for p in range(2, cutoff + 1)
              if all(p % q for q in range(2, isqrt(p) + 1))]
    atoms = [(Fraction(1), 1)]
    for p in primes:
        factor = Fraction(p - 1, p)
        atoms = ([(r, (p - 1) * w) for r, w in atoms]
                 + [(r * factor, w) for r, w in atoms])
    denominator = prod(primes)
    assert len({r for r, w in atoms}) == len(atoms)
    assert sum(w for r, w in atoms) == denominator
    return cutoff, primes, atoms, denominator


def deviation(small, large):
    return Fraction(large - small, large + small) if large else Fraction(1)


def direct_masses(k, x, denominator, atoms):
    scale = 2**k
    # The numerator uses the chosen denominator, common across all scales.
    multiplier = scale * denominator // sum(w for r, w in atoms)
    values = [0] * 8
    for r, w in atoms:
        z = (r - x) * scale
        j = z.numerator // z.denominator
        if -4 <= j < 4:
            values[j + 4] += w * multiplier
    return values


def alternative_small_check(reference):
    # Independently enumerate prime masks, then recompute all eight indicator sums
    # directly at every endpoint. Left continuity gives every cell's value there.
    k = 6
    primes = (2, 3, 5, 7, 11, 13, 17)
    h = Fraction(1, 64)
    support = []
    points = {LEFT, RIGHT}
    for mask in product((False, True), repeat=len(primes)):
        selected = [p for p, on in zip(primes, mask) if on]
        r = Fraction(prod(p - 1 for p in selected), prod(selected))
        w = prod(p - 1 for p, on in zip(primes, mask) if not on)
        support.append((r, w))
        for j in range(-4, 5):
            t = r - j * h
            if LEFT <= t <= RIGHT:
                points.add(t)
    scores = []
    for x in points:
        counts = [sum(w for r, w in support if x + j*h <= r < x + (j+1)*h)
                  for j in BINS]
        scores.append(deviation(min(counts), max(counts)))
    assert min(scores) == reference
    return len(points)


def main():
    laws = {k: atoms_for(k) for k in SCALES}
    common = laws[max(SCALES)][3]
    values = {}
    events = defaultdict(list)
    print("domain", LEFT, RIGHT, "bins", BINS, "common_denominator", common)
    for k, (p, primes, atoms, den) in laws.items():
        assert common % den == 0
        values[k] = direct_masses(k, LEFT, common, atoms)
        stretch = (1 << k) * (common // den)
        relevant = set()
        for r, w in atoms:
            for j in range(-4, 5):
                t = r - Fraction(j, 1 << k)
                if LEFT <= t < RIGHT:
                    events[t].append((k, j, w * stretch))
                    relevant.add(t)
        print("scale", k, "prime_cutoff", p, "prime_count", len(primes),
              "atoms", len(atoms), "distinct_crossings_[left,right)", len(relevant))

    groups = [(k,) for k in SCALES] + [SCALES]
    best = {}
    def check(x):
        for group in groups:
            small = min(min(values[k]) for k in group)
            large = max(max(values[k]) for k in group)
            # Compare numerator/denominator pairs without allocating a Fraction at every cell.
            n, d = (large - small, large + small) if large else (1, 1)
            if group not in best or n * best[group][1] < d * best[group][0]:
                best[group] = (n, d, x, small, large, [values[k][:] for k in group])

    check(LEFT)
    for x in sorted(events):
        # The bin at exact equality is j. Just to the right it becomes j-1.
        # events at LEFT are applied only after deciding the LEFT singleton.
        if x != LEFT:
            check(x)
        for k, j, w in events[x]:
            if j < 4:
                values[k][j+4] -= w
            if j > -4:
                values[k][j+3] += w
    check(RIGHT)
    assert all(min(v) >= 0 for v in values.values())
    print("joint_distinct_crossings_[left,right)", len(events))
    for group, (n, d, x, small, large, rows) in best.items():
        # The first best event may come from a different scale. Find the actual
        # constant cell in the requested group and choose a simpler interior witness.
        own = [t for t, changes in events.items() if any(k in group for k, _, _ in changes)]
        if x != LEFT:
            lo = max([LEFT] + [t for t in own if t < x])
            hi = min([RIGHT] + [t for t in own if t >= x])
            middle = (lo + hi) / 2
            bound = 1
            while not lo < middle.limit_denominator(bound) < hi:
                bound *= 2
            x = middle.limit_denominator(bound)
        for k, sweep_values in zip(group, rows):
            assert sweep_values == direct_masses(k, x, common, laws[k][2])
        score = Fraction(n, d)
        # When small=0<large, L=large/2 remains a minimizer; if large=0 any L>0 works.
        slope = Fraction(small + large, 2*common) if large else Fraction(1)
        assert max(abs(Fraction(v, common) - slope) / slope
                   for row in rows for v in row) == score
        print("k", ",".join(map(str,group)), "min_relative_error", score, "x", x,
              "L", slope, "min_density", Fraction(small, common),
              "max_density", Fraction(large, common))
    count = alternative_small_check(Fraction(*best[(6,)][:2]))
    print("independent_k6_direct_mask_sweep", count, "endpoint_tests_passed")
    print("all_reported_witness_vectors_verified_by_direct_atom_sums")


if __name__ == "__main__":
    main()
