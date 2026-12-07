"""Audit saved skyline nodes using exactly the original child scores and short sums."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from colors import area_components, diagonal_obstruction
from component_fits import fit_area_obstruction
from inventory_colors import colored_inventory_obstruction


def short_sums(labels):
    bits = 1
    for k in labels:
        bits |= (bits << k) | (bits << (k+1))
        bits &= (1 << 64) - 1
    return bits


def skyline_moves(heights, firsts, labels, first):
    bits = short_sums(labels)
    def possible(v):
        return v >= 64 or ((bits >> v) & 1)
    best = None
    for board, columns in enumerate(heights):
        side = len(columns)
        level = min(columns)
        if level == side:
            continue
        x = 0
        while x < side:
            y = columns[x]
            end = x + 1
            while end < side and columns[end] == y:
                end += 1
            if not possible(side-y):
                return []
            if y == level:
                width = end-x
                if not possible(width):
                    return []
                if best is None or width < best[3]:
                    best = (board, x, y, width)
            x = end
    if best is None:
        return []
    board, x, y, width = best
    columns = heights[board]
    side = len(columns)
    empty = firsts[board] == 0
    moves = []
    for k in sorted(labels):
        if all(v == 0 for v in firsts) and first and k != first:
            continue
        for turn in (0, 1):
            if empty and turn == 0:
                continue
            w, h = k+turn, k+1-turn
            if w > width or y+h > side:
                continue
            right, top = x+w, y+h
            corner = (x == 0 or right == side) and (y == 0 or top == side)
            if not empty and corner and k > firsts[board]:
                continue
            score = (1000 * (w == width) + 700 * (top == side)
                     + 400 * (x > 0 and columns[x-1] == top)
                     + 400 * (right < side and columns[right] == top) + 2*k+turn)
            moves.append((score, (board, k, x, y, w, h)))
    moves.sort(key=lambda m: -m[0])
    return moves


def apply(heights, firsts, labels, move):
    b, k, x, y, w, h = move
    child = list(heights)
    child[b] = heights[b][:]
    assert all(v == y for v in child[b][x:x+w])
    child[b][x:x+w] = [y+h] * w
    corners = firsts[:]
    if corners[b] == 0:
        corners[b] = k
    return child, corners, labels-{k}


def replay(sides, labels, first, path):
    state = ([[0]*s for s in sides], [0]*len(sides), set(labels))
    for i in path:
        moves = skyline_moves(*state, first)
        score, move = moves[i]
        # std::sort need not stabilize ties. A tie away from the chosen rank
        # has no effect. Reject an ambiguous chosen move rather than guess.
        if sum(1 for v, _ in moves if v == score) != 1:
            raise ValueError("ambiguous std::sort rank")
        state = apply(*state, move)
    return state


def replay_fixture():
    labels = {2, 3, 4, 5, 6, 7, 9}
    expected = [(0,9,0,0,10,9), (0,6,10,0,6,7), (0,5,10,7,6,5),
                (0,7,0,9,8,7), (0,2,8,9,2,3), (0,4,8,12,5,4), (0,3,13,12,3,4)]
    for depth in range(8):
        state = replay((16,),labels,0,[0]*depth)
        parts = area_components(state[0])
        assert fit_area_obstruction(parts,state[2]) is None
        assert colored_inventory_obstruction(parts,state[2]) is None
        assert diagonal_obstruction(parts,state[2]) is None
        if depth<7:
            assert skyline_moves(*state,0)[0][1] == expected[depth]
        else:
            assert state[0] == [[16]*16]
    # Every subset of these fixed placements is a valid tiled test region.
    # Merging disjoint pieces as one region is allowed for the color inequality.
    for mask in range(1,128):
        placements = [tile for j,tile in enumerate(expected) if mask & (1<<j)]
        region = [(x,y,w,h) for _,_,x,y,w,h in placements]
        assert diagonal_obstruction([region],[k for _,k,*_ in placements]) is None


def audit(cases):
    replay_fixture()
    counts = Counter()
    cases_out = []
    for case in cases:
        first = case["first_corner"]
        raw = case["next"]["raw"]
        path = [int(x) for x in raw.split("resume=")[1].strip().split(",")]
        state = ([[0]*126,[0]*176],[0,0],set(range(1,52)))
        row = dict(first_corner=first, saved_path=path, exclusions={})
        for depth, i in enumerate(path+[None]):
            moves = skyline_moves(*state,first)
            regions = area_components(state[0])
            eligible = fit_area_obstruction(regions,state[2])
            if eligible and "fit_area" not in row["exclusions"]:
                row["exclusions"]["fit_area"] = dict(depth=depth, children=len(moves), **eligible)
            if not eligible and "inventory_color" not in row["exclusions"]:
                colored = colored_inventory_obstruction(regions,state[2])
                if colored:
                    row["exclusions"]["inventory_color"] = dict(depth=depth,children=len(moves),**colored)
            if i is None:
                break
            score,move = moves[i]
            assert sum(s == score for s,_ in moves) == 1
            state = apply(*state,move)
        counts["fixed_corner_paths_replayed"] += 1
        for name, v in row["exclusions"].items():
            counts[name+"_paths_excluded"] += 1
            if v["children"]:
                counts[name+"_excluded_with_original_children"] += 1
        if row["exclusions"]:
            cases_out.append(row)
    return dict(input_run="47486919164", scope="prefix subtrees only", counts=counts,
                n51_witnesses=[], fixed_corner_classes_exhausted=[], exclusions=cases_out)


if __name__ == "__main__":
    source_dir = Path(__file__).resolve().parent.parent
    original = source_dir / "n51-skyline/skyline.cpp"
    data = source_dir / "n51-skyline-receipts/47486919164/coverage.json"
    assert sha256(original.read_bytes()).hexdigest() == "94137871db6598a4d9f31cb7a470d27eab31fa58df84a9f79188da42386fd600"
    assert sha256(data.read_bytes()).hexdigest() == "110a3d4ccbab8af448e10261ae18794a6e752fd83df43f1bbaf856dd096a29c9"
    json.dump(audit(json.loads(data.read_bytes())["cases"]), sys.stdout, indent=2)
    print()
