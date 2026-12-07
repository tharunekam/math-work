"""Check physical oblong squares and solve their prefix-complement exact covers.

Use --catalogue in a W101 checkout containing the original Git blobs to
repeat the full comparison. Without it only integer geometry is checked.
"""
import argparse
import json
from collections import defaultdict
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
CATALOGUE = HERE.parent / "global-two-square-prefix" / "inputs.py"
MAX_LABEL = 160


def check_board(board):
    encoded, side, tiles = board
    inventory = 0
    area = 0
    for i, (label, x, y, width, height) in enumerate(tiles):
        assert all(type(a) is int for a in (label, x, y, width, height))
        assert 1 <= label <= MAX_LABEL
        assert sorted((width, height)) == [label, label + 1]
        assert 0 <= x <= side - width and 0 <= y <= side - height
        bit = 1 << (label - 1)
        assert inventory & bit == 0
        inventory |= bit
        area += width * height
        for _, xx, yy, ww, hh in tiles[:i]:
            assert (x + width <= xx or xx + ww <= x
                    or y + height <= yy or yy + hh <= y)
    assert area == side * side and format(inventory, "x") == encoded
    return inventory, side


def find_covers(anchor, options, limit):
    eligible = [m for m in options if not (m & anchor)]
    by_label = defaultdict(list)
    for m in eligible:
        bits = m
        while bits:
            low = bits & -bits
            by_label[low].append(m)
            bits ^= low
    ordered = sorted((1 << j for j in range(limit)), key=lambda b: len(by_label[b]))

    @lru_cache(maxsize=None)
    def cover(left):
        if not left:
            return ()
        best = None
        for bit in ordered:
            if not left & bit:
                continue
            opts = []
            for m in by_label[bit]:
                if m & left == m:
                    opts.append(m)
                if best is not None and len(opts) >= len(best):
                    break
            if not opts:
                return None
            if best is None or len(opts) < len(best):
                best = opts
            if len(best) == 1:
                break
        for m in best:
            tail = cover(left ^ m)
            if tail is not None:
                return (m,) + tail
        return None

    found = []
    for n in range(anchor.bit_length(), limit + 1):
        left = ((1 << n) - 1) ^ anchor
        result = cover(left)
        if result is not None:
            assert sum(result) == left
            found.append([n, [format(v, "x") for v in result]])
    return len(eligible), found


def compare(boards, limit):
    known, _ = run_path(str(CATALOGUE))["read_square_masks"]()
    assert len(known) == 1452589
    novel = {m: side for m, side in boards.items() if m not in known}
    reachable = {m for m in known | novel.keys() if m.bit_length() <= limit}
    pairs, residuals, complete = [], [], []
    for m, side in novel.items():
        if m.bit_length() > limit:
            continue
        count, completions = find_covers(m, reachable, limit)
        h = format(m, "x")
        complete.extend([n, h, rows] for n, rows in completions)
        for n in range(m.bit_length(), limit + 1):
            rem = ((1 << n) - 1) ^ m
            residual_area = n * (n + 1) * (n + 2) // 3 - side * side
            if residual_area < 1 or not rem:
                continue
            u = isqrt(residual_area)
            if u % 2 or u * u != residual_area or rem.bit_length() >= u:
                continue
            row = [n, side, u, h, format(rem, "x")]
            residuals.append(row)
            if rem in reachable:
                pairs.append(row)
    return dict(novel=len(novel), two_square_solutions=sorted(pairs),
                viable_residuals=sorted(residuals), full_covers=sorted(complete))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="*", type=Path)
    parser.add_argument("--catalogue", action="store_true")
    parser.add_argument("--limit", type=int, choices=range(1, MAX_LABEL + 1), default=MAX_LABEL)
    args = parser.parse_args()
    data = {}
    for path in args.inputs or [HERE / "mixed-anchors-16.json"]:
        boards = json.loads(path.read_text())["boards"]
        for row in boards:
            mask, side = check_board(row)
            assert data.setdefault(mask, side) == side
    report = {"distinct_validated_boards": len(data)}
    if args.catalogue:
        report.update(compare(data, args.limit))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
