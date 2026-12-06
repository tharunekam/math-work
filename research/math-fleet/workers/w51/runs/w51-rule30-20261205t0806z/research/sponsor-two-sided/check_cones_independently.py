"""Cross-check the two-sided budgets with literal Boolean cells and left reconstruction."""
import argparse
import json
from pathlib import Path


def trace(row, h):
    result = []
    for _ in range(h + 1):
        result.append(row[len(row) // 2])
        row = [west ^ (middle or east) for west, middle, east in zip(row, row[1:], row[2:])]
    return result


def extend(cone, right):
    # Left permutivity makes the missing western bit unique for a given right bit.
    h = (len(cone) + 1) // 2
    with_zero = [False, *cone, right]
    value = trace(with_zero, h)[-1]
    left = value != (h % 2 == 0)
    return (left, *cone, right)


def replay(records):
    tested = 0
    for rec in records:
        limit = rec["exterior_population"]
        for radius in [rec["first_empty_h"] - 1]:
            sites = set(rec["previous_witness_sites"])
            assert len(sites - {0}) <= limit
            row = [i in sites for i in range(-radius, radius + 1)]
            assert trace(row, radius) == [i % 2 == 0 for i in range(radius + 1)]
            tested += radius + 1
        frontier = [(True,)]
        for target in rec["counts"]:
            frontier = [candidate for row in frontier for right in [False, True]
                        if sum(candidate := extend(row, right)) - 1 <= limit]
            assert len(frontier) == target
            tested += len(frontier)
    return {"algorithm": "literal Boolean cells, uniquely determined left boundary",
            "all_counts_checked_through_budget": max(rec["exterior_population"] for rec in records),
            "all_witnesses_checked_through_budget": max(rec["exterior_population"] for rec in records),
            "verified_trace_positions_and_surviving_cones": tested}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="+", type=Path)
    args = parser.parse_args()
    rows = [row for path in args.records for row in json.loads(path.read_text())]
    print(json.dumps(replay(rows), indent=2))
