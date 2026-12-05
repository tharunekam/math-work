"""Find and independently validate colorings of completed ten-point triple systems."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random


def complete_supports(triples, representative):
    triple_masks = [sum(1 << x for x in triples[index]) for index in representative]
    assert len(set(triple_masks)) == len(triple_masks)
    assert all((a & b).bit_count() <= 1 for a, b in combinations(triple_masks, 2))
    pairs = [(1 << x) | (1 << y) for x, y in combinations(range(10), 2)]
    return triple_masks + [p for p in pairs if all(t & p != p for t in triple_masks)]


def find_coloring(supports, row_number):
    all_colors = (1 << 10) - 1
    neighbors = [[j for j, b in enumerate(supports) if i != j and a & b]
                 for i, a in enumerate(supports)]
    rng = random.Random(row_number)
    # Try inexpensive randomized greedy assignments first. The fallback branches
    # over every available color, modulo permutations of the unused colors.
    for attempt in range(49):
        colors = [-1] * len(supports)
        forbidden = [0] * len(supports)
        tie_order = list(range(len(supports)))
        rng.shuffle(tie_order)

        def assign(remaining, used):
            if not remaining:
                return True
            edge = max(remaining, key=lambda e: (forbidden[e].bit_count(),
                       len(neighbors[e]), tie_order[e]))
            available = all_colors & ~forbidden[edge]
            if not available:
                return False
            fresh = available & ~used
            options = (available & used) | (fresh & -fresh)
            choices = [c for c in range(10) if options & (1 << c)]
            # Prefer a color already excluded at neighboring vertices, which
            # preserves more options for subsequent assignments.
            rng.shuffle(choices)
            choices.sort(key=lambda c: sum(not (forbidden[j] & (1 << c))
                         for j in neighbors[edge] if colors[j] < 0))
            if attempt < 48:
                choices = choices[:1]
            rest = remaining - {edge}
            for color in choices:
                bit = 1 << color
                colors[edge] = color
                changed = [j for j in neighbors[edge] if colors[j] < 0 and not forbidden[j] & bit]
                for j in changed:
                    forbidden[j] |= bit
                if assign(rest, used | bit):
                    return True
                for j in changed:
                    forbidden[j] ^= bit
                colors[edge] = -1
            return False

        if assign(set(range(len(supports))), 0):
            return [sorted(s for s, c in zip(supports, colors) if c == k) for k in range(10)]
    raise ValueError(f"Row {row_number} has no ten-color assignment")


def validate(triples, representatives, rows):
    """Reconstruct all supports using point tuples, independently of bitmask search."""
    assert len(rows) == len(representatives)
    for number, (indices, classes) in enumerate(zip(representatives, rows)):
        blocks = [tuple(sorted(triples[i])) for i in indices]
        covered = Counter(p for triple in blocks for p in combinations(triple, 2))
        assert all(n == 1 for n in covered.values()), number
        expected = sorted(blocks + [p for p in combinations(range(10), 2) if p not in covered])
        assert len(classes) == 10, number
        seen = []
        for group in classes:
            points = []
            for mask in group:
                assert isinstance(mask, int) and 0 <= mask < 1024, (number, mask)
                support = tuple(p for p in range(10) if mask >> p & 1)
                points.extend(support)
                seen.append(support)
            assert len(set(points)) == len(points), number
        assert sorted(seen) == expected, number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("representatives", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = json.loads(args.representatives.read_text())
    assert data["n"] == 10
    rows = [find_coloring(complete_supports(data["triples"], indices), number)
            for number, indices in enumerate(data["representatives"])]
    validate(data["triples"], data["representatives"], rows)
    args.output.write_text(json.dumps(rows, separators=(",", ":")) + "\n")
    print(f"{len(rows)} rows, {sum(len(g) for row in rows for g in row)} supports verified")


if __name__ == "__main__":
    main()
