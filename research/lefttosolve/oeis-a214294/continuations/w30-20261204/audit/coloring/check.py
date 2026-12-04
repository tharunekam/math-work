"""Verify the side-33 coloring countermodel and a local weighted inequality."""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import platform


HOLES = frozenset({
    (0, 3), (0, 21), (0, 25), (0, 29), (3, 2), (3, 30), (4, 5),
    (28, 27), (29, 2), (29, 30), (32, 3), (32, 7), (32, 11), (32, 29),
})
# Coordinates measured from the northeast, rows south and columns west.
NE_WEIGHT = {
    (0, 0): 12, (0, 1): -20, (0, 2): 19, (0, 3): -15, (0, 4): -2,
    (0, 5): 2, (0, 6): 2, (0, 7): -4, (1, 0): -6, (1, 1): 25,
    (1, 2): -19, (1, 3): -2, (1, 4): 2, (2, 0): -5, (2, 1): -9,
    (2, 2): 8, (2, 3): -4, (2, 4): -4, (2, 6): -2, (3, 0): 5,
    (3, 1): 5, (3, 2): -21, (5, 2): -5,
}


def load_masks(path, expected_hash, expected_count):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == expected_hash
    result = [set(map(tuple, m)) for m in json.loads(data)]
    assert len(result) == expected_count
    return result


def signed(points):
    return [sum((-1)**r for r, c in points if c % 3 == j) for j in range(3)]


def main(old_path, lifted_path):
    old = load_masks(old_path, '2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662', 33)
    lifted = load_masks(lifted_path, 'af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754', 27)
    board = set(product(range(33), repeat=2))
    assert len(HOLES) == 14 and HOLES <= board
    assert all(r != 16 and c != 16 for r, c in HOLES)
    quadrants = [sum((r > 16, c > 16) == (south, east) for r, c in HOLES)
                 for south, east in product((False, True), repeat=2)]
    assert quadrants == [3, 4, 4, 3]
    hit_counts = []
    for south, east in product((False, True), repeat=2):
        local = {(32-r if south else r, 32-c if east else c) for r, c in HOLES}
        hit_counts.append([sum(bool(local & group) for group in sets) for sets in (old, lifted)])
    assert hit_counts == [[33, 27]] * 4
    transpose = lambda ps: {(c, r) for r, c in ps}
    assert signed(board) == signed(transpose(board)) == [11, 11, 11]
    assert signed(HOLES) == [2, 2, 2] and signed(transpose(HOLES)) == [-2, -2, -2]
    # Enumerate every tile in NE-local coordinates, which also run over the board.
    scores = []
    for r, c, a, b in product(range(31), range(31), (0, 2), (0, 2)):
        tile = {(r+a, c+j) for j in range(3)} | {(r+i, c+b) for i in range(3)}
        assert len(tile) == 5
        assert len(set(signed(tile))) == len(set(signed(transpose(tile)))) == 1
        scores.append(sum(NE_WEIGHT.get(p, 0) for p in tile))
    assert len(scores) == 3844 and max(scores) == 0
    board_score = sum(NE_WEIGHT.values())
    hole_score = sum(NE_WEIGHT.get((r, 32-c), 0) for r, c in HOLES)
    assert (board_score, hole_score) == (-38, -40)
    print(json.dumps(dict(python=platform.python_version(), board=33, holes=len(HOLES),
              quadrants=quadrants, cross_holes=0, corner_hits=hit_counts,
              signed_coloring=[signed(HOLES), signed(transpose(HOLES))],
              tile_identities_checked=len(scores), local_inequality_max_tile=max(scores),
              local_inequality_board=board_score, local_inequality_holes=hole_score),
              sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('local_hole_cuts', type=Path)
    parser.add_argument('lifted_nw_masks', type=Path)
    args = parser.parse_args()
    main(args.local_hole_cuts, args.lifted_nw_masks)
