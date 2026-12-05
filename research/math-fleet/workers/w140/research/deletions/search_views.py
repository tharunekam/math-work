"""Search W140's seven signed deletion conditions in the 16-point projective seed."""

from itertools import combinations
import json
from pathlib import Path

here = Path(__file__).resolve().parent
from projective_seed import bad_masks, orient, projection, views

PINS = ((6, 7, 8, True), (7, 8, 9, False), (6, 7, 9, False), (6, 8, 9, False),
        (4, 5, 6, True), (8, 10, 11, True), (11, 12, 13, True))
DELETIONS = [
    [(tuple(v - int(v > hole) for v in (a, b, c)), value)
     for a, b, c, value in PINS if hole not in (a, b, c)]
    for hole in range(16)
]


def masks(order, sign):
    return sum(1 << hole for hole, pins in enumerate(DELETIONS)
               if all((orient[tuple(order[v] for v in triple)] == sign) == value for triple, value in pins))


def main():
    all_labels = (1 << 16) - 1
    seen = set()
    good = {}
    for center in views():
        projected = projection(*center)
        if not projected:
            continue
        order, a, b = projected
        if tuple(order) in seen:
            continue
        seen.add(tuple(order))
        for reverse in (False, True):
            ordered = order[::-1] if reverse else order
            for sign in (False, True):
                eligible = []
                for removed in ordered:
                    points = [v for v in ordered if v != removed]
                    coverage = masks(points, sign)
                    if coverage and not any(coverage | old == old for old in good):
                        eligible.append((removed, points, coverage))
                if not eligible:
                    continue
                valid = bad_masks(ordered, sign)
                for removed, points, coverage in eligible:
                    if not (valid >> removed) & 1:
                        continue
                    if any(all(orient[triple] != sign for triple in zip(six, six[1:], six[2:]))
                           for six in combinations(points, 6)):
                        continue
                    if any(coverage | old == old for old in good):
                        continue
                    for old in list(good):
                        if old | coverage == coverage:
                            del good[old]
                    good[coverage] = dict(center=center, normal=(a, b), reverse_order=reverse,
                                          positive_determinant=sign, removed_input=removed, order=points)
                    (here / "views.json").write_text(json.dumps(good, indent=2) + "\n")
                    best_pair = max(((x | y).bit_count() for x, y in combinations(good, 2)), default=0)
                    print("order", len(seen), "mask", coverage, "pair covers", best_pair, flush=True)
                    if best_pair == 16:
                        return
    print("sampled orders", len(seen), "complete cover", any(
        a | b == all_labels for a, b in combinations(good, 2)), flush=True)


if __name__ == "__main__":
    main()
