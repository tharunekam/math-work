"""From a complete W101 checkout, reproduce the finite partial-square covers.

Each named JSON file contains physical squares from one construction. At least
one square in a returned arrangement is novel relative to the original census.
A residual has square area and fits the longest remaining oblong. It still
needs a tiling. Use --max-fixed 2 to reproduce the two-fixed comparison, or
omit that option to try every number of fixed squares in the indicated prefix.
"""
import argparse
import json
from collections import defaultdict
from math import isqrt
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / "global-two-square-prefix" / "inputs.py"
VERIFY = run_path(str(HERE / "verify_inventories.py"))["check_board"]


def input_boards(path):
    data = json.loads(path.read_text())
    if "squares" in data:
        for square in data["squares"]:
            yield square["mask"], square["side"], square["tiles"]
    else:
        yield from data.get("secondPass", data)["boards"]


def tables(limit):
    lookup = [[0] * 256 for _ in range((limit + 7) // 8)]
    for i, row in enumerate(lookup):
        for byte in range(1, 256):
            low = byte & -byte
            k = i * 8 + low.bit_length()
            row[byte] = row[byte ^ low] + k * (k + 1)
    return lookup


def square_side(mask, lookup):
    raw = mask.to_bytes(len(lookup), "little")
    area = sum(row[byte] for row, byte in zip(lookup, raw))
    side = isqrt(area)
    assert side * side == area and side > 0
    return side


def search(known, additions, cap, threshold, max_fixed):
    prefix = [(1 << n) - 1 for n in range(cap + 1)]
    total = {n * (n + 1) * (n + 2) // 3: n for n in range(1, cap + 1)}
    area_matches = defaultdict(list)
    for area, n in total.items():
        for side in range(2, isqrt(area - 1) + 1, 2):
            area_matches[area - side * side].append((n, side))

    lookup = tables(cap)
    sides = {m: square_side(m, lookup) for m in known | additions
             if m.bit_length() <= cap}
    novel = sorted((additions - known) & sides.keys())
    best, short, full = {}, {}, []
    states = 0

    def visit(stack, used, area, eligible):
        nonlocal states
        for i, m in enumerate(eligible):
            states += 1
            new = used | m
            piece_area = area + sides[m] ** 2
            stack.append(m)
            full_n = total.get(piece_area)
            if full_n is not None and new == prefix[full_n]:
                full.append((full_n, [format(z, "x") for z in stack]))
            for n, residual_side in area_matches[piece_area]:
                if new > prefix[n]:
                    continue
                rem = prefix[n] ^ new
                if not rem or rem.bit_length() >= residual_side:
                    continue
                size = rem.bit_count()
                row = [size, n, residual_side, format(rem, "x"),
                       [format(z, "x") for z in stack]]
                key = (len(stack), n)
                if key not in best or size < best[key][0]:
                    best[key] = row
                if size <= threshold:
                    short.setdefault(rem, row)
            if max_fixed is None or len(stack) < max_fixed:
                children = [q for q in eligible[i + 1:] if not (q & m)]
                if children:
                    visit(stack, new, piece_area, children)
            stack.pop()

    for anchor in novel:
        eligible = [q for q in sides if not (q & anchor)]
        visit([anchor], anchor, sides[anchor] ** 2, eligible)
    return dict(eligible_novel=len(novel), eligible_all=len(sides), states=states,
                full=full, minima=[(list(key), val) for key, val in sorted(best.items())],
                short_partners=list(short.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--limit", type=int, choices=range(1, 161), required=True)
    parser.add_argument("--threshold", type=int, default=18)
    parser.add_argument("--max-fixed", type=int)
    args = parser.parse_args()
    if args.max_fixed is not None and args.max_fixed < 2:
        parser.error("--max-fixed must be at least 2")
    known, _ = run_path(str(ORIGINAL))["read_square_masks"]()
    assert len(known) == 1452589
    additions = set()
    for path in args.files:
        for board in input_boards(path):
            if int(board[0], 16).bit_length() > args.limit:
                continue
            mask, _ = VERIFY(board)
            additions.add(mask)
    result = search(known, additions, args.limit, args.threshold, args.max_fixed)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
