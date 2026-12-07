"""Pack labelled oblongs or integer-scaled dominoes into square boards."""

import argparse
import json
import os
from pathlib import Path

import ortools
from ortools.sat.python import cp_model

from validate import verify


def conjunction(model, a, b, name):
    flag = model.new_bool_var(name)
    model.add_implication(flag, a)
    model.add_implication(flag, b)
    model.add_bool_or([a.Not(), b.Not(), flag])
    return flag


def on_edge(model, presence, coordinate, endpoint, name):
    flag = model.new_bool_var(name)
    model.add_implication(flag, presence)
    model.add(coordinate == endpoint).only_enforce_if(flag)
    model.add(coordinate != endpoint).only_enforce_if([presence, flag.Not()])
    return flag


def make_model(tiles, sides, stripes, *, allow_partial=False, tile_kind="oblong"):
    if tile_kind not in ("oblong", "domino"):
        raise ValueError("Unknown tile kind")
    longer_sides = {k: 2 * k if tile_kind == "domino" else k + 1 for k in tiles}
    if sum(k * longer_sides[k] for k in tiles) != sum(s * s for s in sides):
        raise ValueError("The total tile area differs from the total board area")
    model = cp_model.CpModel()
    largest = max(sides)
    coordinates, options = {}, {}
    board_options = [[] for _ in sides]
    for k in tiles:
        x = model.new_int_var(0, largest - k, f"x{k}")
        y = model.new_int_var(0, largest - k, f"y{k}")
        coordinates[k] = x, y
        choices = []
        for board, side in enumerate(sides):
            for width, height in ((k, longer_sides[k]), (longer_sides[k], k)):
                if max(width, height) > side:
                    continue
                name = f"b{board}_k{k}_w{width}"
                active = model.new_bool_var(name)
                model.add(x + width <= side).only_enforce_if(active)
                model.add(y + height <= side).only_enforce_if(active)
                xint = model.new_optional_fixed_size_interval_var(x, width, active, "x_" + name)
                yint = model.new_optional_fixed_size_interval_var(y, height, active, "y_" + name)
                choices.append(active)
                options[k, board, width, height] = active
                board_options[board].append((k, width, height, active, x, y, xint, yint))
        if allow_partial:
            model.add_at_most_one(choices)
        else:
            model.add_exactly_one(choices)

    parity = {}
    if stripes:
        for k, pair in coordinates.items():
            for axis, coordinate in enumerate(pair):
                odd = model.new_bool_var(f"odd{axis}_{k}")
                model.add_modulo_equality(odd, coordinate, 2)
                parity[k, axis] = odd

    for board, side in enumerate(sides):
        rows = board_options[board]
        occupied = sum(width * height * active for _, width, height, active, *_ in rows)
        if allow_partial:
            model.add(occupied <= side * side)
        else:
            model.add(occupied == side * side)
        model.add_no_overlap_2d([row[6] for row in rows], [row[7] for row in rows])
        model.add_cumulative([row[6] for row in rows], [row[2] for row in rows], side)
        model.add_cumulative([row[7] for row in rows], [row[1] for row in rows], side)
        lengths = [[] for _ in range(4)]
        corners = [[] for _ in range(4)]
        stripe_sums = [[], []]
        for k, width, height, active, x, y, _, _ in rows:
            name = f"b{board}_k{k}_w{width}"
            left = on_edge(model, active, x, 0, "left_" + name)
            right = on_edge(model, active, x, side - width, "right_" + name)
            bottom = on_edge(model, active, y, 0, "bottom_" + name)
            top = on_edge(model, active, y, side - height, "top_" + name)
            for target, length, flag in zip(lengths, (height, height, width, width),
                                             (left, right, bottom, top)):
                target.append(length * flag)
            for i, (horizontal, vertical) in enumerate(((left, bottom), (left, top),
                                                        (right, bottom), (right, top))):
                corner = conjunction(model, horizontal, vertical, f"c{i}_" + name)
                corners[i].append((k, corner))
                if i == 0 and width > height:
                    model.add(corner == 0)
            if stripes:
                for axis, span, cross in ((0, width, height), (1, height, width)):
                    if span % 2 == 1:
                        odd_start = conjunction(model, active, parity[k, axis], f"s{axis}_" + name)
                        stripe_sums[axis].append(cross * (active - 2 * odd_start))
        for boundary in lengths:
            if allow_partial:
                model.add(sum(boundary) <= side)
            else:
                model.add(sum(boundary) == side)
        # Independent square isometries can move its largest corner tile to (0,0).
        # Transposition there preserves the corner and makes its width the shorter side.
        corner_indices = []
        for entries in corners:
            flags = [flag for _, flag in entries]
            if allow_partial:
                model.add_at_most_one(flags)
            else:
                model.add_exactly_one(flags)
            corner_indices.append(sum(k * flag for k, flag in entries))
        for other in corner_indices[1:]:
            model.add(corner_indices[0] >= other)
        if stripes:
            # A board's even-indexed columns minus its odd-indexed columns, and similarly rows.
            for terms in stripe_sums:
                charge = sum(terms)
                board_charge = side * (side % 2)
                if allow_partial:
                    # Each uncovered unit cell contributes either +1 or -1.
                    uncovered = side * side - occupied
                    model.add(charge >= board_charge - uncovered)
                    model.add(charge <= board_charge + uncovered)
                else:
                    model.add(charge == board_charge)
    if allow_partial:
        # Prioritize occupied area, then the number of placed tiles.
        model.maximize(sum((width * height * (len(tiles) + 1) + 1) * active
                           for (_, _, width, height), active in options.items()))
    error = model.validate()
    if error:
        raise ValueError(error)
    return model, coordinates, options


def solve(tiles, sides, *, seed, seconds, stripes, workers, trace=False, tile_kind="oblong"):
    model, coordinates, options = make_model(tiles, sides, stripes, tile_kind=tile_kind)
    solver = cp_model.CpSolver()
    params = solver.parameters
    params.max_time_in_seconds = seconds
    params.random_seed = seed
    params.num_search_workers = workers
    params.log_search_progress = trace
    params.use_energetic_reasoning_in_no_overlap_2d = True
    params.use_timetabling_in_no_overlap_2d = True
    status = solver.solve(model)
    result = dict(status=solver.status_name(status), seed=seed, seconds=seconds,
                  stripes=stripes, workers=workers, sides=sides, tiles=tiles,
                  ortools=ortools.__version__, stats=solver.response_stats())
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        pieces = []
        for (k, board, width, height), flag in options.items():
            if solver.boolean_value(flag):
                x, y = coordinates[k]
                pieces.append(dict(k=k, board=board, width=width, height=height,
                                   x=solver.value(x), y=solver.value(y)))
        result["cells_verified"] = verify(tiles, sides, pieces, tile_kind=tile_kind)
        result["pieces"] = pieces
    elif status not in (cp_model.UNKNOWN, cp_model.INFEASIBLE):
        raise RuntimeError(result)
    return result


def self_test(stripes):
    # Recamán's example in the comments to MathOverflow 314229.
    witness = [(9, 0, 0, 9, 10), (7, 9, 0, 7, 8), (2, 9, 8, 3, 2),
               (4, 12, 8, 4, 5), (6, 0, 10, 7, 6), (5, 7, 10, 5, 6), (3, 12, 13, 4, 3)]
    pieces = [dict(k=k, board=0, x=x, y=y, width=w, height=h) for k, x, y, w, h in witness]
    tiles = sorted(piece["k"] for piece in pieces)
    assert verify(tiles, [16], pieces) == 256
    result = solve(tiles, [16], seed=1, seconds=30, stripes=stripes, workers=1)
    assert result.get("cells_verified") == 256, result
    # Both pieces fit individually and their areas sum to 36. They cannot tile the board.
    negative = solve([2, 5], [6], seed=1, seconds=10, stripes=stripes, workers=1)
    assert negative["status"] == "INFEASIBLE", negative
    # Only tile 1 fits in the 2x2 board. Total area on the two boards is nevertheless correct.
    paired = solve([1, 2, 3], [2, 4], seed=1, seconds=10, stripes=stripes, workers=1)
    assert paired["status"] == "INFEASIBLE", paired
    print("Fixture 16x16 verified and rediscovered; single- and two-board negatives reproduced.", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--seconds", type=int, default=780)
    parser.add_argument("--stripes", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    self_test(args.stripes)
    workers = min(4, len(os.sched_getaffinity(0)))
    result = solve(list(range(1, 52)), [126, 176], seed=args.seed, seconds=args.seconds,
                   stripes=args.stripes, workers=workers, trace=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(result["stats"])
    print("Validated occupied cells:", result.get("cells_verified"))


if __name__ == "__main__":
    main()
