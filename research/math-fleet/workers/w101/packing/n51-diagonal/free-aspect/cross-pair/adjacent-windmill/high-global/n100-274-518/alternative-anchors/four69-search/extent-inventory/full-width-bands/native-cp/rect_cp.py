"""Solve integral oblong inventories on rectangular boards using pinned OR-Tools."""
import argparse
import json
import sys
from pathlib import Path

import ortools
from ortools.sat.python import cp_model


def replay(tiles, width, height, labels):
    expected = sorted(labels)
    if sorted(t[0] for t in tiles) != expected or len(set(expected)) != len(expected):
        raise ValueError("Tile inventory differs")
    cells = bytearray(width * height)
    for k, x, y, w, h in tiles:
        if sorted((w, h)) != [k, k + 1] or min(x, y) < 0 or x + w > width or y + h > height:
            raise ValueError("Invalid tile")
        for v in range(y, y + h):
            lo = v * width + x
            if any(cells[lo:lo+w]):
                raise ValueError("Overlap")
            cells[lo:lo+w] = bytes([1]) * w
    if 0 in cells:
        raise ValueError("Uncovered cell")
    return len(cells)


def solve(case, radius=None, seconds=90, workers=4, seed=0, grid=0):
    width, height = case["side"]
    labels, hints = case["labels"], case["hints"]
    if sum(k * (k + 1) for k in labels) != width * height:
        raise ValueError("Area mismatch")
    model = cp_model.CpModel()
    starts = [[], []]
    ends = [[], []]
    intervals = [[], []]
    sizes = [[], []]
    turns = []
    for i, k in enumerate(labels):
        r = model.new_bool_var(f"rotate_{k}")
        turns.append(r)
        if hints[i][0] != k:
            raise ValueError("Wrong order of hint labels")
        model.add_hint(r, int(hints[i][3] == k + 1))
        for axis, board in enumerate((width, height)):
            span = k + r if axis == 0 else k + 1 - r
            guess = hints[i][axis + 1]
            low = max(0, guess - radius) if radius is not None else 0
            high = min(board - k, guess + radius) if radius is not None else board - k
            if low > high:
                model.add_bool_or([])
                low = high = 0
            start = model.new_int_var(low, high, f"start_{axis}_{k}")
            end = model.new_int_var(0, board, f"end_{axis}_{k}")
            intervals[axis].append(model.new_interval_var(start, span, end, f"interval_{axis}_{k}"))
            sizes[axis].append(span)
            starts[axis].append(start)
            ends[axis].append(end)
            model.add_hint(start, max(low, min(high, guess)))
    model.add_no_overlap_2d(*intervals)
    for axis, board in enumerate((width, height)):
        opposite = (height, width)[axis]
        model.add_cumulative(intervals[axis], sizes[1-axis], opposite)
        if radius is None:
            biggest = labels.index(max(labels))
            model.add(starts[axis][biggest] + ends[axis][biggest] <= board)
        cuts = {0, board - 1}
        if grid:
            cuts.update(range(grid, board - 1, grid))
        for cut in sorted(cuts):
            total = []
            for i, k in enumerate(labels):
                hit = model.new_bool_var(f"hit_{axis}_{cut}_{k}")
                if cut == 0:
                    model.add(starts[axis][i] == 0).only_enforce_if(hit)
                    model.add(starts[axis][i] > 0).only_enforce_if(hit.Not())
                elif cut == board - 1:
                    model.add(ends[axis][i] == board).only_enforce_if(hit)
                    model.add(ends[axis][i] < board).only_enforce_if(hit.Not())
                else:
                    left = model.new_bool_var(f"before_{axis}_{cut}_{k}")
                    right = model.new_bool_var(f"after_{axis}_{cut}_{k}")
                    model.add(starts[axis][i] <= cut).only_enforce_if(left)
                    model.add(starts[axis][i] > cut).only_enforce_if(left.Not())
                    model.add(ends[axis][i] > cut).only_enforce_if(right)
                    model.add(ends[axis][i] <= cut).only_enforce_if(right.Not())
                    model.add_bool_and([left, right]).only_enforce_if(hit)
                    model.add_bool_or([left.Not(), right.Not(), hit])
                extra = turns[i].Not() if axis == 0 else turns[i]
                long_side = model.new_bool_var(f"long_{axis}_{cut}_{k}")
                model.add_bool_and([hit, extra]).only_enforce_if(long_side)
                model.add_bool_or([hit.Not(), extra.Not(), long_side])
                total.append(k * hit + long_side)
            model.add(sum(total) == opposite)
    error = model.validate()
    if error:
        raise ValueError(error)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = seed
    status = solver.solve(model)
    result = dict(status=solver.status_name(status), ortools=ortools.__version__, radius=radius,
                  seconds=seconds, workers=workers, seed=seed, internalCutSpacing=grid, bounds=case["side"],
                  branches=solver.num_branches, conflicts=solver.num_conflicts,
                  wallSeconds=solver.wall_time, deterministicTime=solver.response_proto.deterministic_time)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        result["tiles"] = [[k, solver.value(starts[0][i]), solver.value(starts[1][i]),
                            k + solver.value(turns[i]), k + 1 - solver.value(turns[i])]
                           for i, k in enumerate(labels)]
        result["replayedCells"] = replay(result["tiles"], width, height, labels)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--seconds", type=float, default=90)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--grid", type=int, default=0)
    parser.add_argument("--radius", type=int)
    args = parser.parse_args()
    cases = json.loads(args.inputs.read_text())
    with args.out.open("w", buffering=1) as out:
        for number, case in enumerate(cases):
            value=solve(case,args.radius,args.seconds,args.workers,args.seed,args.grid)
            out.write(json.dumps(dict(case=number,inventory=case.get("inventory"),**value))+"\n")


if __name__ == "__main__":
    main()
