"""Filter nine-hole corner profiles by the signed stripes and exact local cover.

Corners are ordered northwest, northeast, southwest, southeast. For three-hole
profiles the exceptional corner is northwest. Directions are in physical
coordinates, and representatives are chosen to satisfy the nine-hole area law.
"""
import argparse
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path

from corner_pairs import Corner


def contribution(row, col):
    by_col = [0, 0, 0]
    by_row = [0, 0, 0]
    by_col[col % 3] = (-1) ** (row % 2)
    by_row[row % 3] = (-1) ** (col % 2)
    return (by_col[0] - by_col[2], by_col[1] - by_col[2],
            by_row[0] - by_row[2], by_row[1] - by_row[2], by_col[2], by_row[2])


def signature(points):
    columns = zip(*(contribution(*p) for p in points))
    return tuple(sum(values) for values in columns)


def normalize(sums):
    return (*sums[:4], sums[4] % 2, sums[5] % 2)


def target(side):
    board = [(side % 2) * ((side + 2 - r) // 3) for r in range(3)]
    tile_count, remainder = divmod(side * side - 9, 5)
    if remainder:
        raise ValueError("incompatible with the area law")
    return (board[0] - board[2], board[1] - board[2],
            board[0] - board[2], board[1] - board[2],
            board[2] - tile_count, board[2] - tile_count)


def oriented(side, corner, pair):
    return [(side - 1 - i if corner & 2 else i,
             side - 1 - j if corner & 1 else j) for i, j in pair]


def complements(side, pairs, corners):
    required = target(side)
    indices = defaultdict(list)
    for ids in product(range(len(pairs)), repeat=len(corners)):
        points = [point for corner, idx in zip(corners, ids)
                  for point in oriented(side, corner, pairs[idx])]
        signed = signature(points)
        needed = normalize(tuple(x - y for x, y in zip(required, signed)))
        indices[needed].append(ids)
    return indices


def profile(side, pairs, narrow):
    # Four double corners, and a ninth hole somewhere outside their squares.
    four = complements(side, pairs, range(4))
    outside = [(ids, cell) for cell in product(range(6), repeat=2)
               for ids in four.get(normalize(contribution(*cell)), [])]
    # One triple corner, and three doubles. With two holes in the 9-square,
    # that pair must belong to the already enumerated narrow list.
    three = complements(side, pairs, (1, 2, 3))
    small = list(product(range(9), repeat=2))
    annulus = sorted(set(product(range(15), repeat=2)).difference(small))
    tested, feasible = 0, []
    corner = Corner(15)
    for a, b, c in combinations(small, 3):
        ids = three.get(normalize(signature((a, b, c))))
        if ids:
            tested += 1
            if corner.admits((a, b, c)):
                feasible.append({"points": [a, b, c], "other_corners": ids})
    for a, b in narrow:
        for c in annulus:
            ids = three.get(normalize(signature((a, b, c))))
            if ids:
                tested += 1
                if corner.admits((a, b, c)):
                    feasible.append({"points": [a, b, c], "other_corners": ids})
    return {"representative": side, "residue": side % 6,
            "four_double_profiles": outside,
            "triples_after_signed_filter": tested,
            "triple_patterns": len(feasible),
            "triple_profiles": sum(len(row["other_corners"]) for row in feasible),
            "corner_search_nodes": corner.nodes, "feasible": feasible}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("classification", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    table = json.loads(args.classification.read_text())
    pairs = [[tuple(p) for p in row] for row in table["fifteen_feasible_pairs"]]
    narrow = [[tuple(p) for p in row] for row in table["nine_feasible_pairs"]]
    results = [profile(side, pairs, narrow) for side in (42, 37, 32, 33, 52, 47)]
    args.output.write_text(json.dumps(results, separators=(",", ":")) + "\n")
    for row in results:
        print(row["residue"], len(row["four_double_profiles"]),
              row["triples_after_signed_filter"], row["triple_patterns"],
              row["triple_profiles"], row["corner_search_nodes"])


if __name__ == "__main__":
    main()
