"""Verify the local obstruction in two different ways, using Python integers."""

from __future__ import annotations

import argparse
import json
from pathlib import Path


def bitset_search(horizon: int, size: int, required: int) -> dict:
    """Try the next chosen element up to the least missing sum."""
    total_budget = size * (size + 1) // 2 - required
    odd_budget = size * size // 4 - required // 2
    odd_mask = sum(1 << n for n in range(1, 2 * horizon + 1, 2))
    calls = passed = leaves = highest = 0

    def extend(points: int, sums: int, count: int, odd: int, last: int) -> None:
        nonlocal calls, passed, leaves, highest
        calls += 1
        all_repeats = count * (count + 1) // 2 - sums.bit_count()
        odd_repeats = odd * (count - odd) - (sums & odd_mask).bit_count()
        if all_repeats > total_budget or odd_repeats > odd_budget:
            return
        passed += 1
        first_gap = ((sums + 1) ^ sums).bit_length() - 1
        highest = max(highest, first_gap)
        if first_gap > horizon:
            leaves += 1
            return
        if count >= size:
            return
        for n in range(last + 1, first_gap + 1):
            new_sums = sums | (points << n) | (1 << (2 * n))
            extend(points | (1 << n), new_sums, count + 1, odd + n % 2, n)

    extend(0, 0, 0, 0, -1)
    return dict(calls=calls, admitted_prefixes=passed, surviving_branches=leaves,
                maximum_first_missing=highest)


def position_search(horizon: int, size: int, required: int) -> dict:
    """Decide each position separately, maintaining explicit pair multiplicities."""
    total_budget = size * (size + 1) // 2 - required
    odd_budget = size * size // 4 - required // 2
    multiplicity = [0] * (2 * horizon + 1)
    points: list[int] = []
    calls = leaves = 0

    def visit(n: int, repeats: int, odd_repeats: int) -> None:
        nonlocal calls, leaves
        calls += 1
        if repeats > total_budget or odd_repeats > odd_budget:
            return
        if n > horizon:
            leaves += 1
            return
        if multiplicity[n]:
            visit(n + 1, repeats, odd_repeats)
        # No cardinality guard: the two collision budgets suffice at this horizon.
        new_sums = [n + p for p in points] + [2 * n]
        for s in new_sums:
            if multiplicity[s]:
                repeats += 1
                odd_repeats += s % 2
            multiplicity[s] += 1
        points.append(n)
        visit(n + 1, repeats, odd_repeats)
        points.pop()
        for s in new_sums:
            multiplicity[s] -= 1

    visit(0, 0, 0)
    return dict(calls=calls, surviving_selections=leaves)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    report = {"size": 26, "target": [0, 328], "pair_budget": 22,
              "odd_pair_budget": 5, "uses_representation_cap": False, "runs": {}}
    for horizon in (60, 61):
        report["runs"][horizon] = {
            "bitset": bitset_search(horizon, 26, 329),
            "positions": position_search(horizon, 26, 329),
        }
    assert report["runs"][60]["bitset"]["surviving_branches"] > 0
    assert report["runs"][60]["positions"]["surviving_selections"] > 0
    assert report["runs"][61]["bitset"] == {
        "calls": 92668, "admitted_prefixes": 16651, "surviving_branches": 0,
        "maximum_first_missing": 61,
    }
    assert report["runs"][61]["positions"]["surviving_selections"] == 0
    output = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
