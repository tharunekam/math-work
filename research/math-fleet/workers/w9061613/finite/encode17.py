"""Independently reconstruct the whole 17-square CNF in lania980's finite release."""

from itertools import combinations, product
from hashlib import sha256
from pathlib import Path
import argparse
import json


def physical_tiles(n):
    tiles = []
    for x, y in product(range(n), repeat=2):
        for dx, dy in product((-1, 1), repeat=2):
            if 0 <= x + 2 * dx < n and 0 <= y + 2 * dy < n:
                cells = {(x + t * dx, y) for t in range(3)}
                cells.update((x, y + t * dy) for t in range(3))
                tiles.append(cells)
    return tiles


def encode(n, budget):
    board = list(product(range(n), repeat=2))
    holes = {p: i for i, p in enumerate(board, start=1)}
    incident = {p: [holes[p]] for p in board}
    tiles = physical_tiles(n)
    for i, tile in enumerate(tiles, start=len(board) + 1):
        for p in tile:
            incident[p].append(i)
    clauses = []
    for p in board:
        options = incident[p]
        clauses.append(options)
        clauses.extend([-a, -b] for a, b in combinations(options, 2))
    top = len(board) + len(tiles)
    counters = []
    previous = []
    for i, p in enumerate(board, start=1):
        row = list(range(top + 1, top + 1 + min(i, budget)))
        top += len(row)
        counters.append(row)
        if not row:
            clauses.append([-holes[p]])
            continue
        clauses.append([-holes[p], row[0]])
        for j, old in enumerate(previous):
            clauses.append([-old, row[j]])
            carry = [-old, -holes[p]]
            if j + 1 < budget:
                carry.append(row[j + 1])
            clauses.append(carry)
        previous = row
    return top, clauses, tiles, counters


def physical_control(n, chosen):
    tiles = physical_tiles(n)
    cells = set()
    for i in chosen:
        assert cells.isdisjoint(tiles[i])
        cells.update(tiles[i])
    holes = n * n - len(cells)
    _, clauses, _, counters = encode(n, holes)
    true = {n * n + i + 1 for i in chosen}
    count = 0
    for i, p in enumerate(product(range(n), repeat=2)):
        if p not in cells:
            true.add(i + 1)
            count += 1
        true.update(counters[i][:count])
    assert all(any((abs(v) in true) == (v > 0) for v in c) for c in clauses)
    return {"side": n, "tiles": len(chosen), "holes": holes}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dimacs", type=Path)
    args = parser.parse_args()
    families = [physical_control(3, [0]), physical_control(4, [0])]
    pieces = physical_tiles(6)
    selected = [0, next(i for i, tile in enumerate(pieces) if tile.isdisjoint(pieces[0]))]
    families.append(physical_control(6, selected))
    variables, clauses, tiles, _ = encode(17, 9)
    dimacs = (f"p cnf {variables} {len(clauses)}\n" +
              "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)).encode("ascii")
    digest = sha256(dimacs).hexdigest()
    assert (variables, len(clauses), len(tiles), digest) == (
        3754, 47364, 900, "ae0e58470474f305607b6ff5d0f5370a538f0050fac7092200b6ebf8844a08e3")
    if args.dimacs:
        args.dimacs.write_bytes(dimacs)
    print(json.dumps({"variables": variables, "clauses": len(clauses), "tiles": len(tiles),
                      "sha256": digest, "physical_positive_controls": families}, indent=2))


if __name__ == "__main__":
    main()
