"""Exhaustive integer checks of the finite decreasing-cost packing inequality."""
from itertools import combinations_with_replacement, product
import json


def prefix(values):
    out = [0]
    for weight in values:
        out.append(out[-1] + weight)
    return out


def main():
    prefix_comparisons = 0
    compressed_comparisons = 0
    strict_deficits = 0
    comparison_cases = 0
    for width in range(1, 7):
        for asc in combinations_with_replacement(range(6), width):
            costs = prefix(asc[::-1])
            for d in range(1, width + 1):
                for a in range(d + 1):
                    assert a * costs[d] <= d * costs[a]
                    prefix_comparisons += 1
                for gaps in product(range(width + 1), repeat=3):
                    total = sum(gaps)
                    charged = sum(costs[g] for g in gaps)
                    if max(gaps) <= d:
                        assert total * costs[d] <= d * charged
                        compressed_comparisons += 1
                    if d * charged < total * costs[d]:
                        assert max(gaps) > d
                        strict_deficits += 1
                    comparison_cases += 1
    print(json.dumps(dict(prefix_comparisons=prefix_comparisons,
                          three_gap_cases=comparison_cases,
                          bounded_three_gap_cases=compressed_comparisons,
                          strict_deficits_with_a_witness=strict_deficits), indent=2))


if __name__ == '__main__':
    main()
