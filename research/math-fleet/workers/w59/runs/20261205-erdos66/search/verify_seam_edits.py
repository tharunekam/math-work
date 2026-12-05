"""Verify the seven-edit lower bound at the first uncertified row of the H4373 witness."""
import argparse
import hashlib
import itertools
import json
from math import isqrt
from pathlib import Path


SOURCE_SHA256 = "d7f92d5d56d0dd64ccfc31a1a5ef1b4c688f417e3a9d66c4b0b852384e24231a"


def band(n):
    k = (n + 1).bit_length() - 1
    radius = 2 * (1 + isqrt(k - 1))
    return 2 * k - radius, 2 * k + radius


def recount_edits(counts, points, changes, horizon, intervals):
    # For F the original indicator and D its signed change, the change
    # to the ordered pair counts is exactly 2 F*D + D*D.
    difference = {}
    for x, delta in changes:
        for a in points:
            if x + a > horizon:
                break
            n = x + a
            difference[n] = difference.get(n, 0) + 2 * delta
        for y, other in changes:
            n = x + y
            if n <= horizon:
                difference[n] = difference.get(n, 0) + delta * other
    difference.setdefault(horizon, 0)
    distance = 0
    for n, correction in difference.items():
        if n < 64:
            continue
        low, high = intervals[n]
        value = counts[n] + correction
        # A free new membership at the horizon can only increase this last
        # row. Ignore its lower bound, which makes this rejection conservative.
        distance += max(0, value - high, low - value if n < horizon else 0)
    return distance


def verify(source):
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("Expected the original archived H4373 witness")
    data = json.loads(raw)
    horizon = data["horizon"]
    points = data["elements"]
    original = set(points)
    assert horizon == 4373 and points == sorted(original) and all(0 <= a < horizon for a in points)
    counts = [0] * (horizon + 1)
    for a in points:
        for b in points:
            if a + b > horizon:
                break
            counts[a + b] += 1
    intervals = [band(n) if n >= 64 else (0, horizon + 1) for n in range(horizon + 1)]
    assert all(intervals[n][0] <= counts[n] <= intervals[n][1] for n in range(64, horizon))
    pairs = [(a, horizon - a) for a in points if 2 * a < horizon and horizon - a in original]
    assert len(pairs) == 20 and counts[horizon] == 40 and intervals[horizon][1] == 32
    absent = [a for a in range(horizon) if a not in original]
    free = sum(1 << a for a in absent)
    critical = {}
    for pair in pairs:
        for x in pair:
            # Necessary when deleting x, even if further original members are deleted.
            critical[x] = [x + a for a in points if 64 <= x + a < horizon
                           and counts[x + a] - (1 if a == x else 2) < intervals[x + a][0]]
    gain = {}
    for n in {n for rows in critical.values() for n in rows}:
        # With a single added y these are all possible ways to add any pair at n.
        candidates = {n - a for a in points if n - a >= 0 and n - a not in original}
        if n % 2 == 0 and n // 2 not in original:
            candidates.add(n // 2)
        gain[n] = sum(1 << y for y in candidates)

    def single(x):
        feasible = free
        for n in critical[x]:
            feasible &= gain[n]
        return feasible

    none = sum(not critical[x] or not critical[y] for x, y in pairs)
    one = [single(x) | single(y) for x, y in pairs]
    max_one = max(sum(bool(a & (1 << z)) for a in one) for z in absent)
    assert none == 1 and max_one == 3
    histogram = [0] * (len(pairs) + 1)
    checked = 0
    best_distance = None
    for z in absent:
        later = free & -(1 << (z + 1))
        if not later:
            continue
        z_bit = 1 << z
        mates = {}
        for x, rows in critical.items():
            choices = later
            for n in rows:
                if gain[n] & z_bit:
                    continue
                # Both new points can also form the pair z+(n-z).
                joint = 1 << (n - z) if n >= z else 0
                choices &= gain[n] | joint
                if choices == 0:
                    break
            mates[x] = choices
        # at_least[j] marks possible second insertions w allowing an endpoint
        # from at least j distinct reflected pairs to pass all its critical rows.
        at_least = [later] + [0] * len(pairs)
        for i, (x, y) in enumerate(pairs):
            mask = mates[x] | mates[y]
            for j in range(i + 1, 0, -1):
                at_least[j] |= at_least[j - 1] & mask
        for j in range(len(pairs)):
            histogram[j] += (at_least[j] & ~at_least[j + 1]).bit_count()
        histogram[-1] += at_least[-1].bit_count()
        pending = at_least[4]
        while pending:
            bit = pending & -pending
            pending ^= bit
            w = bit.bit_length() - 1
            possible = [[x for x in pair if mates[x] & bit] for pair in pairs]
            for selected in itertools.combinations([group for group in possible if group], 4):
                for removed in itertools.product(*selected):
                    checked += 1
                    changes = [(z, 1), (w, 1)] + [(x, -1) for x in removed]
                    distance = recount_edits(counts, points, changes, horizon, intervals)
                    if distance == 0:
                        raise ValueError("Surviving six-edit repair")
                    best_distance = distance if best_distance is None else min(best_distance, distance)
    assert sum(histogram) == len(absent) * (len(absent) - 1) // 2
    return {"source_sha256": SOURCE_SHA256, "exclusive_horizon": horizon,
            "obstruction_row": horizon, "old_ordered_pairs": counts[horizon],
            "row_upper": intervals[horizon][1], "reflected_pairs": pairs,
            "maximum_eligible_pairs_zero_additions": none,
            "maximum_eligible_pairs_one_addition": max_one,
            "two_additions_histogram_by_eligible_pair_count": histogram,
            "six_edit_candidates_recounted": checked,
            "minimum_relaxed_band_distance_over_recounted_candidates": best_distance,
            "necessary_edits_below_horizon": 7}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    print(json.dumps(verify(parser.parse_args().witness), indent=2))
