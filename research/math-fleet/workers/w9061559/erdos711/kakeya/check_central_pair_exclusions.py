#!/usr/bin/env python3
"""Exact integer audit of pair-exclusion masks and low-totient odd thresholds.
No Lean or catalog verdict. Run with Python 3.10+.
"""
from math import gcd
from collections import Counter
import json
import random
import sys


def units(m):
    return [u for u in range(1, m) if gcd(u, m) == 1]


def divisors(m):
    return [t for t in range(1, m + 1) if m % t == 0]


def pair_masks(m, ell, us):
    inverses = [pow(u, -1, m) for u in us]
    masks = [0] * ell
    for delta in range(1, ell):
        mask = 0
        for i, inv in enumerate(inverses):
            j = delta * inv % m
            if min(j, m - j) >= ell:
                mask |= 1 << i
        masks[delta] = mask
    # Independent forward construction, using central indices rather than inverses.
    forward = [0] * ell
    for i, u in enumerate(us):
        bit = 1 << i
        for j in range(ell, m - ell + 1):
            delta = j * u % m
            if 0 < delta < ell:
                forward[delta] |= bit
    assert masks == forward
    return masks


def verify_subsets(m, ell, masks):
    """All subsets of [0,ell) containing 0. Each pruned subtree is covered
    by its monotone exclusion mask and its maximum attainable cardinality.
    The exact disjoint subtree weights sum to 2**(ell-1).
    """
    nodes = pruned = covered = max_depth = 0
    min_slack = m

    def visit(start, h, excluded, candidates):
        nonlocal nodes, pruned, covered, max_depth, min_slack
        nodes += 1
        max_depth = max(max_depth, h)
        count = excluded.bit_count()
        min_slack = min(min_slack, count - h + 1)
        assert count >= h - 1, (m, ell, h, count)
        if count >= h + ell - start - 1:
            pruned += 1
            covered += 1 << (ell - start)
            return
        covered += 1  # the current subset, excluding all remaining choices
        for i, mask in enumerate(candidates):
            b = start + i
            new = excluded | mask
            n = new.bit_count()
            if n >= h + ell - b - 1:
                # Child has h+1 holes, and ell-b-1 still available.
                nodes += 1
                max_depth = max(max_depth, h + 1)
                min_slack = min(min_slack, n - h)
                pruned += 1
                covered += 1 << (ell - b - 1)
            else:
                child = [candidates[j] | masks[j - i]
                         for j in range(i + 1, len(candidates))]
                visit(b + 1, h + 1, new, child)

    visit(1, 1, 0, masks[1:])
    assert covered == 1 << (ell - 1)
    return dict(nodes=nodes, pruned=pruned, max_depth=max_depth,
                min_slack=min_slack, normalized_subsets_power=ell - 1)


def actual_excluded(m, k, holes, us):
    mask = 0
    for i, u in enumerate(us):
        inv = pow(u, -1, m)
        x = sorted(b * inv % m for b in holes)
        gap = max([m + x[0] - x[-1]] +
                  [b - a for a, b in zip(x, x[1:])])
        if gap < k + 1:
            mask |= 1 << i
    return mask


def audit_small():
    counts = Counter()
    rng = random.Random(7119061559)
    for m in range(3, 201):
        us = units(m)
        phi = len(us)
        ds = divisors(m)
        central = min(m // t * max(min(j, t - j) for j in units(t))
                      for t in ds if t > 1)
        for ell in sorted({1, central, max(1, central // 2),
                           max(1, min(central, m * phi // (m + 2 * phi)))}):
            masks = pair_masks(m, ell, us)
            counts['mask_profiles'] += 1
            ratios = {}
            for t in ds[1:]:
                ut = units(t)
                ct = sum((m // t) * min(j, t - j) >= ell for j in ut)
                ratios[t] = phi * ct // len(ut)
                assert ct > 0 and phi * ct % len(ut) == 0
                # Mobius interval count bound, weaker by 2*tau(t).
                assert ct * m >= len(ut) * (m - 2 * ell) - 2 * len(divisors(t)) * m
                counts['central_stratum_checks'] += 1
            for delta in range(1, ell):
                t = m // gcd(m, delta)
                assert masks[delta].bit_count() == ratios[t]
                counts['pair_fibre_checks'] += 1
            for _ in range(20):
                h = rng.randrange(1, ell + 1)
                holes = [0] + sorted(rng.sample(range(1, ell), h - 1))
                mask = 0
                differences = set()
                for i, a in enumerate(holes):
                    for b in holes[i + 1:]:
                        delta = b - a
                        differences.add(delta)
                        mask |= masks[delta]
                assert mask & ~actual_excluded(m, m - ell, holes, us) == 0
                counts['actual_unit_mask_checks'] += 1
                if h > 1:
                    tmax = max(m // gcd(m, delta) for delta in differences)
                    assert tmax * len(ds) >= 2 * (h - 1)
                    assert mask.bit_count() >= ratios[tmax]
                    # Pair exclusion count with the explicit divisor error.
                    assert mask.bit_count() * m * tmax >= (
                        phi * (m - 2 * ell) * tmax - 2 * m * m * len(ds))
                    counts['large_order_checks'] += 1
    # Lower cutoff control: the two holes are compatible with every direction.
    for m in (15, 105, 315, 1155):
        p = min(t for t in divisors(m) if t > 1)
        k = (m + m // p) // 2 - 1
        holes = [0, m // p]
        assert actual_excluded(m, k, holes, units(m)) == 0
        assert all(m // t >= 3 for t in divisors(m) if 1 < t < m)
        counts['negative_controls'] += 1
    return dict(counts)


def main(bound):
    records = []
    for m in range(3, bound + 1, 2):
        us = units(m)
        if 2 * len(us) >= m - 1:
            continue  # existing high-totient analytic theorem covers these
        p = min(t for t in divisors(m) if t > 1)
        k = (m + m // p) // 2
        ell = m - k
        masks = pair_masks(m, ell, us)
        rec = dict(modulus=m, phi=len(us), threshold=k,
                   pair_masks=ell - 1, **verify_subsets(m, ell, masks))
        # Sharp obstruction at one term below the threshold.
        assert actual_excluded(m, k - 1, [0, m // p], us) == 0
        assert all(m // t >= 3 for t in divisors(m) if 1 < t < m)
        records.append(rec)
    out = dict(scope='Exact finite Python audit, not Lean or catalog acceptance',
               bound=bound, low_totient_moduli=len(records),
               nodes=sum(r['nodes'] for r in records),
               pruned=sum(r['pruned'] for r in records),
               pair_masks=sum(r['pair_masks'] for r in records),
               max_depth=max(r['max_depth'] for r in records),
               sharp_controls=len(records), small_audit=audit_small(),
               records=records, failures=0)
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3003)
