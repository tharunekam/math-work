"""Read the projected orientation of every 15-point witness and check the geometry directly."""
import json
from math import comb
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

POINTS = range(16)
# The H1 DIMACS allocates the 560 increasing triples first, in lexicographic order.
TRIPLES = {triple: index for index, triple in enumerate(combinations(POINTS, 3))}
FIXED = {(6, 7, 8): True, (7, 8, 9): False, (6, 7, 9): True,
         (6, 8, 9): True, (3, 4, 5): False, (10, 11, 12): True, (7, 9, 10): True}

def geometry(record):
    deleted = record["deleted"]
    points = [p for p in POINTS if p != deleted]
    model = int(record["true_variables"], 16)
    def sign(triple):
        return bool(model & (1 << TRIPLES[triple]))
    def monochromatic(v, bit):
        return all(sign(t) == bit for t in combinations(v, 3))
    def chain(v, bit):
        return all(sign(triple) == bit for triple in zip(v, v[1:], v[2:]))
    if any(sign(t) != bit for t, bit in FIXED.items() if deleted not in t):
        raise ValueError(f"Wrong fixed orientation after deleting {deleted}")
    for four in combinations(points, 4):
        signs = list(map(sign, combinations(four, 3)))
        if sum(a != b for a, b in zip(signs, signs[1:])) > 1:
            raise ValueError(f"Packet violation on {four}")
    if any(monochromatic(v, True) for v in combinations(points, 5)):
        raise ValueError(f"Positive monochromatic five-set after deleting {deleted}")
    if any(monochromatic(v, False) for v in combinations(points, 6)):
        raise ValueError(f"Negative monochromatic six-set after deleting {deleted}")
    for a, b in combinations(points, 2):
        inside = [x for x in points if a < x < b]
        def has_chain(size, bit):
            return any(chain((a, *middle, b), bit) for middle in combinations(inside, size-2))
        if (has_chain(4, False) and has_chain(4, True)) or (has_chain(5, False) and has_chain(3, True)):
            raise ValueError(f"Joined chains with endpoints {a,b} after deleting {deleted}")
    fives = [v for v in combinations(points, 5) if monochromatic(v, False)]
    return {"deleted": deleted, "packets": comb(len(points), 4), "negative_mono_five_count": len(fives),
            "first_negative_mono_five": fives[0] if fives else None}

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    args = parser.parse_args()
    records = json.loads(args.models.read_text())
    if [r["deleted"] for r in records] != list(POINTS):
        raise ValueError("Expected one model for each single-point deletion")
    print(json.dumps([geometry(r) for r in records], indent=2))
