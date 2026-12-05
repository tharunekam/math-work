"""Search for two-square tilings with one known prefix packed as a rectangle.

Build the solver with g++ -std=c++17 -O3 -o fixed_square fixed_square.cpp.
Run python3 survey.py ./fixed_square --budget 15000.
"""
import argparse
import json
import subprocess
from collections import Counter
from math import isqrt


# Huang and Korf, JAIR 46 (2013), Table 8. The order-34 layout is Giovanni
# Resta's 119-by-120 dissection in ../r121/prefix-dissection-data.json.
PREFIX_RECTANGLES = {
    34: [(119, 120)],
    29: [(62, 145)],
    28: [(56, 145), (70, 116)],
    27: [(63, 116)],
    26: [(42, 156), (52, 126), (56, 117), (63, 104), (72, 91), (78, 84)],
    25: [(45, 130), (65, 90), (75, 78)],
    24: [(40, 130), (52, 100), (65, 80)],
    23: [(40, 115), (46, 100)],
    22: [(44, 92)],
    20: [(35, 88), (44, 70), (55, 56)],
}


def prefix_area(n):
    return n * (n + 1) * (n + 2) // 3


def cases(max_delta):
    for prefix, dimensions in PREFIX_RECTANGLES.items():
        for n in range(max(39, prefix + 1), prefix + max_delta + 1):
            total = prefix_area(n)
            # Each board has even area, so both square sides are even.
            for a in range(2, isqrt(total // 2) + 1, 2):
                b = isqrt(total - a * a)
                if b % 2 or a * a + b * b != total:
                    continue
                for outer, inner in sorted({(a, b), (b, a)}):
                    for width, height in dimensions:
                        assert width * height == prefix_area(prefix)
                        if max(width, height) <= inner:
                            yield n, prefix, width, height, outer, inner


def inventories(prefix, n, target):
    """Enumerate all masks whose total oblong area equals target."""
    def half_sums(start, stop):
        terms = [(0, 0)]
        for k in range(start, stop):
            area = k * (k + 1)
            bit = 1 << (k - prefix - 1)
            terms += [(s + area, mask | bit) for s, mask in terms
                      if s + area <= target]
        return terms

    midpoint = (prefix + n) // 2
    by_area = {}
    for area, mask in half_sums(prefix + 1, midpoint + 1):
        by_area.setdefault(area, []).append(mask)
    for area, right in half_sums(midpoint + 1, n + 1):
        for left in by_area.get(target - area, ()):
            yield left | right


def full_lines_fit(tiles, side):
    """A horizontal and a vertical line through each tile must span the board."""
    for index, (width, height, _) in enumerate(tiles):
        if max(width, height) > side:
            return False
        possible = 1
        for other, (w, h, _) in enumerate(tiles):
            if other != index:
                possible |= (possible << w) | (possible << h)
        if any(((possible >> (side - d)) & 1) == 0 for d in (width, height)):
            return False
    return True


def partition_tiles(n, prefix, mask):
    outer, inner = [], []
    for k in range(prefix + 1, n + 1):
        board = outer if mask & (1 << (k - prefix - 1)) else inner
        board.append((k, k + 1, k))
    return outer, inner


def check_cells(side, tiles, placements):
    dimensions = {k: sorted((w, h)) for w, h, k in tiles}
    assert sorted(p[0] for p in placements) == sorted(dimensions)
    occupied = set()
    for label, x, y, width, height in placements:
        assert dimensions[label] == sorted((width, height))
        assert x >= 0 and y >= 0 and x + width <= side and y + height <= side
        for col in range(x, x + width):
            for row in range(y, y + height):
                assert (col, row) not in occupied
                occupied.add((col, row))
    assert len(occupied) == side * side


def solve_boards(solver, boards, budget):
    lines = []
    for index, (side, tiles) in enumerate(boards):
        fields = [index, side, budget, len(tiles)]
        for tile in tiles:
            fields.extend(tile)
        lines.append(" ".join(map(str, fields)))
    result = subprocess.run([solver], input="\n".join(lines), text=True,
                            capture_output=True, check=True)
    answers = {}
    for line in result.stdout.splitlines():
        fields = list(map(int, line.split()))
        index, status, visits = fields[:3]
        assert (len(fields) - 3) % 5 == 0
        placements = [fields[i:i + 5] for i in range(3, len(fields), 5)]
        if status == 1:
            check_cells(*boards[index], placements)
        assert index not in answers and status in (-1, 0, 1)
        answers[index] = (status, visits, placements)
    assert len(answers) == len(boards)
    return answers


def survey(solver, max_delta, budget):
    fixtures = [
        (16, [(k, k + 1, k) for k in (2, 3, 4, 5, 6, 7, 9)]),
        (3, [(1, 9, 1)]),
        (2, [(1, 2, 1), (1, 2, 2)]),
    ]
    checks = solve_boards(solver, fixtures, 1000000)
    assert [checks[i][0] for i in range(3)] == [1, 0, 1]
    counts = Counter()
    cached = {}
    outer_index, outer_boards = {}, []
    candidates = []
    for n, prefix, width, height, outer, inner in cases(max_delta):
        key = (n, prefix, outer)
        if key not in cached:
            tested, passing = 0, []
            for mask in inventories(prefix, n, outer * outer):
                tested += 1
                tiles, remaining = partition_tiles(n, prefix, mask)
                if full_lines_fit(tiles, outer):
                    passing.append((mask, tiles, remaining))
            cached[key] = tested, passing
        tested, passing = cached[key]
        counts['cases'] += 1
        counts['assignments'] += tested
        previous = len(candidates)
        for mask, outside, remaining in passing:
            inside = [(width, height, 0), *remaining]
            if not full_lines_fit(inside, inner):
                continue
            outer_key = (*key, mask)
            if outer_key not in outer_index:
                outer_index[outer_key] = len(outer_boards)
                outer_boards.append((outer, outside))
            case = (n, prefix, width, height, outer, inner, mask)
            candidates.append((case, outer_index[outer_key], inside))
        counts['nonempty_cases'] += len(candidates) > previous
    counts['passing_both'] = len(candidates)
    first = solve_boards(solver, outer_boards, budget)
    remaining_cases = [(case, idx, tiles) for case, idx, tiles in candidates
                       if first[idx][0] != 0]
    inner_boards = [(case[5], tiles) for case, _, tiles in remaining_cases]
    second = solve_boards(solver, inner_boards, budget)
    unresolved, witnesses = [], []
    for index, (case, outer_id, _) in enumerate(remaining_cases):
        a, b = first[outer_id], second[index]
        if a[0] == b[0] == 1:
            witnesses.append((case, a[2], b[2]))
        elif b[0] != 0:
            unresolved.append(case)
    return {
        'screen': counts,
        'external_boards': len(first),
        'external_counts': Counter(a[0] for a in first.values()),
        'external_visits': sum(a[1] for a in first.values()),
        'internal_boards': len(second),
        'internal_counts': Counter(a[0] for a in second.values()),
        'internal_visits': sum(a[1] for a in second.values()),
        'unresolved': unresolved, 'witnesses': witnesses, 'fixtures': checks,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver')
    parser.add_argument('--budget', type=int, default=15000)
    parser.add_argument('--max-delta', type=int, default=24)
    args = parser.parse_args()
    if args.budget < 1 or not 1 <= args.max_delta <= 28:
        parser.error('Expected a positive node budget and a label-count difference from 1 to 28.')
    print(json.dumps(survey(args.solver, args.max_delta, args.budget)))
