"""Construct and verify finite Sidon prefixes with a full initial interval of gaps."""

import argparse
import json
from itertools import combinations, combinations_with_replacement
from math import isqrt

from extension import primitive_powers


def cut_ruler(p, length):
    if p < 3 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("expected an odd prime")
    period = p * (p - 1)
    if not 0 < length < period:
        raise ValueError("length must be positive and below the period")
    generator, powers = primitive_powers(p)
    residues = [i + (p - 1) * ((i - value) % p) for i, value in enumerate(powers)]
    by_field_value = dict(zip(powers, residues))

    # A cut k loses the oriented edge from b to b+d precisely on (b,b+d].
    changes = [0] * (period + 1)
    unavailable = wrap_total = 0
    for d in range(1, length + 1):
        ratio = powers[d % (p - 1)]
        if ratio == 1 or d % p == 0:
            unavailable += 1
            continue
        low = d * pow(ratio - 1, -1, p) % p
        b = by_field_value[low]
        a = by_field_value[low * ratio % p]
        assert (a - b) % period == d
        start, stop = (b + 1) % period, (a + 1) % period
        changes[start] += 1
        changes[stop] -= 1
        if stop < start:
            changes[0] += 1
            changes[period] -= 1
        wrap_total += d

    current = total = 0
    best_cost = length + 1
    best_cut = 0
    for k, change in enumerate(changes[:-1]):
        current += change
        assert current >= 0
        total += current
        if current < best_cost:
            best_cost, best_cut = current, k
    assert total == wrap_total
    initial = sorted((x - best_cut) % period for x in residues)
    gaps = {b - a for a, b in combinations(initial, 2)}
    missing = sorted(set(range(1, length + 1)) - gaps)
    assert len(missing) == unavailable + best_cost
    assert period * len(missing) <= period * unavailable + wrap_total
    return initial, missing, generator, best_cut


def insert(marks, old_sums, offsets, upper_bound):
    for x in range(upper_bound, -1, -1):
        candidate = [x + offset for offset in offsets]
        if any(y in marks for y in candidate):
            continue
        new_sums = {y + z for y, z in combinations_with_replacement(candidate, 2)}
        if not old_sums.isdisjoint(new_sums):
            continue
        # Most rejections occur at the first few mixed sums.
        if any(y + a in old_sums or y + a in new_sums for y in candidate for a in marks):
            continue
        cross = {y + a for y in candidate for a in marks}
        assert len(cross) == len(candidate) * len(marks)
        marks.update(candidate)
        old_sums.update(new_sums, cross)
        return
    raise ArithmeticError("no location within the proven range")


def construct(p, target_count=None):
    length = isqrt(p**3 // 2)
    initial, missing, generator, phase = cut_ruler(p, length)
    marks = set(initial)
    old_sums = {a + b for a, b in combinations_with_replacement(initial, 2)}
    repaired = 0
    for d in missing:
        if any(a + d in marks for a in marks):
            continue
        k = len(marks)
        insert(marks, old_sums, [0, d], (2*k + 3)*k*(k + 1)//2 + 8*k)
        repaired += 1
    base_size = len(marks)
    if target_count is not None:
        if target_count < base_size:
            raise ValueError(f"base set already has {base_size} marks")
        while len(marks) < target_count:
            k = len(marks)
            insert(marks, old_sums, [0], (k + 1)*k*(k + 1)//2 + 2*k)
    ordered = sorted(marks)
    final_gaps = {b-a for a,b in combinations(ordered, 2)}
    final_sums = {a+b for a,b in combinations_with_replacement(ordered, 2)}
    n = len(ordered)
    assert len(final_gaps) == n * (n-1) // 2
    assert len(final_sums) == n * (n+1) // 2 and final_sums == old_sums
    assert all(d in final_gaps for d in range(1, length+1))
    return {"prime": p, "primitive_root": generator, "cut": phase, "guaranteed_gap_interval": length,
            "missing_before_repair": len(missing), "repairs": repaired,
            "base_marks": base_size, "final_marks": n, "max_mark": ordered[-1],
            "unique_gaps": len(final_gaps), "unique_sums": len(final_sums)}, ordered


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--prime", type=int, default=17)
    ap.add_argument("--target-count", type=int)
    ap.add_argument("--show-marks", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        rows = [construct(p, n)[0] for p, n in [(3, 8), (7, 16), (11, 22), (17, 31),
                                                 (31, 48), (53, 82), (101, 150)]]
        print(json.dumps(rows, indent=2))
    else:
        row, points = construct(args.prime, args.target_count)
        if args.show_marks:
            row["marks"] = points
        print(json.dumps(row, indent=2))
