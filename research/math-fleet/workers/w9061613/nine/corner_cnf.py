"""Infeasibility formulas for the nine- and fifteen-deep open physical corners."""
from itertools import product, combinations
from pathlib import Path
import json


def at_most(clauses, next_var, inputs, k):
    previous = []
    for i, literal in enumerate(inputs):
        row = list(range(next_var, next_var + min(i + 1, k)))
        next_var += len(row)
        clauses.append([-literal, row[0]])
        for j, old in enumerate(previous):
            clauses.append([-old, row[j]])
            clauses.append([-old, -literal] + ([row[j + 1]] if j + 1 < k else []))
        previous = row
    return next_var


def build(depth, candidates, accepted):
    width = depth + 2
    core = list(product(range(depth), repeat=2))
    holes = {p: i + 1 for i, p in enumerate(product(range(9), repeat=2))}
    occupants = {p: ([holes[p]] if p in holes else []) for p in product(range(width), repeat=2)}
    first_tile = len(holes) + 1
    next_var = first_tile
    for r, c, a, b in product(range(depth), range(depth), (0, 2), (0, 2)):
        cells = {(r + a, c + k) for k in range(3)} | {(r + k, c + b) for k in range(3)}
        if not any(x < depth and y < depth for x, y in cells):
            continue
        for p in cells:
            occupants[p].append(next_var)
        next_var += 1
    tile_count = next_var - first_tile
    clauses = [occupants[p] for p in core]
    for group in occupants.values():
        clauses.extend([-a, -b] for a, b in combinations(group, 2))
    next_var = at_most(clauses, next_var, holes.values(), 2)
    if candidates is None:
        for a, b in accepted:
            clauses.append([-holes[tuple(a)], -holes[tuple(b)]])
    else:
        selectors = []
        for pair in candidates:
            if pair in accepted:
                continue
            selectors.append(next_var)
            for p in pair:
                clauses.append([-next_var, holes[tuple(p)]])
            next_var += 1
        clauses.append(selectors)
    return "p cnf %d %d\n" % (next_var - 1, len(clauses)) + "".join(
        " ".join(map(str, clause)) + " 0\n" for clause in clauses), tile_count


def main():
    import argparse
    from hashlib import sha256
    parser = argparse.ArgumentParser()
    parser.add_argument("table", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    table = json.loads(args.table.read_text())
    all_pairs = table["nine_feasible_pairs"]
    small_set = table["fifteen_feasible_pairs"]
    for depth, before, after in [(9, None, all_pairs), (15, all_pairs, small_set)]:
        cnf, tiles = build(depth, before, after)
        dest = args.output / ("corner%d.cnf" % depth)
        dest.write_bytes(cnf.encode("ascii"))
        print(depth, cnf.splitlines()[0], tiles, sha256(cnf.encode("ascii")).hexdigest())


if __name__ == "__main__":
    main()
