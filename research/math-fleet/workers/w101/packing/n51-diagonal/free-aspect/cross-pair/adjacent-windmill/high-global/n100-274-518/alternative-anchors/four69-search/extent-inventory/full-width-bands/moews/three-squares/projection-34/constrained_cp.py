"""Find a physical 376-square for the 34 remaining MO 314229 labels."""
import argparse
import json
from pathlib import Path

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE / name).read_text())


def edge_bank(labels, placements, side):
    bank = []
    for wall in range(4):
        codes = []
        for k, x, y, w, h in placements:
            if (x == 0, x + w == side, y == 0, y + h == side)[wall]:
                normal = w if wall < 2 else h
                codes.append(2 * labels.index(k) + normal - k)
        bank.append(codes)
    return bank


def validate(side, labels, board):
    if sorted(t[0] for t in board) != labels:
        raise ValueError("inventory differs")
    cells = bytearray(side * side)
    for k, x, y, w, h in board:
        if sorted((w, h)) != [k, k + 1] or min(x, y) < 0 or x + w > side or y + h > side:
            raise ValueError("invalid placement dimensions")
        for v in range(y, y + h):
            offset = v * side + x
            if any(cells[offset:offset + w]):
                raise ValueError("overlap")
            cells[offset:offset + w] = bytes([1]) * w
    if not all(cells):
        raise ValueError("uncovered cell")


def encode(side, labels, roots, hint=None, symmetry=True):
    model = cp_model.CpModel()
    x_intervals, y_intervals, widths, heights = [], [], [], []
    tile_vars, corner_vars = [], [[], [], [], []]
    wall_codes = [[] for _ in range(4)]
    for k in labels:
        x = model.new_int_var(0, side - k, f"x{k}")
        y = model.new_int_var(0, side - k, f"y{k}")
        rotation = model.new_bool_var(f"rotation{k}")
        ex = model.new_int_var(k, side, f"right{k}")
        ey = model.new_int_var(k, side, f"top{k}")
        w, h = k + rotation, k + 1 - rotation
        x_intervals.append(model.new_interval_var(x, w, ex, f"horizontal{k}"))
        y_intervals.append(model.new_interval_var(y, h, ey, f"vertical{k}"))
        widths.append(w)
        heights.append(h)
        tile_vars.append((x, y, rotation))
        touching = []
        for wall, (coord, value) in enumerate(((x, 0), (ex, side), (y, 0), (ey, side))):
            touch = model.new_bool_var(f"edge_{wall}_{k}")
            model.add(coord == value).only_enforce_if(touch)
            model.add(coord != value).only_enforce_if(touch.negated())
            digit = model.new_int_var(0, 2, f"shape_{wall}_{k}")
            natural_digit = 1 if wall < 2 else 2
            model.add_allowed_assignments([touch, rotation, digit], [
                (0, 0, 0), (0, 1, 0), (1, 0, natural_digit), (1, 1, 3 - natural_digit),
            ])
            wall_codes[wall].append(digit)
            touching.append(touch)
        for j, (lr, bt) in enumerate(((0, 2), (0, 3), (1, 2), (1, 3))):
            at_corner = model.new_bool_var(f"corner_{j}_{k}")
            model.add(at_corner <= touching[lr])
            model.add(at_corner <= touching[bt])
            model.add(at_corner >= touching[lr] + touching[bt] - 1)
            corner_vars[j].append(at_corner)
    model.add_no_overlap_2d(x_intervals, y_intervals)
    model.add_cumulative(x_intervals, heights, side)
    model.add_cumulative(y_intervals, widths, side)
    for corner in corner_vars:
        model.add_exactly_one(corner)
    allowed = []
    for root in roots:
        digits = [0] * len(labels)
        for c in root:
            i, normal = divmod(c, 2)
            if digits[i]:
                raise ValueError("duplicate root label")
            digits[i] = 1 + normal
        if sum((labels[i] + 2 - d) for i, d in enumerate(digits) if d) != side:
            raise ValueError("edge heights do not total the side")
        allowed.append(digits)
    for digits in wall_codes:
        model.add_allowed_assignments(digits, allowed)
    if symmetry:
        x, y, rotation = tile_vars[-1]
        model.add(rotation == 0)
        model.add(2*x + labels[-1] <= side)
        model.add(2*y + labels[-1] + 1 <= side)
    if hint:
        poses = [list(t) for t in hint]
        if symmetry:
            leader = next(t for t in poses if t[0] == labels[-1])
            if leader[3] != leader[0]:
                poses = [[k, Y, X, H, W] for k, X, Y, W, H in poses]
            span_x = max(t[1] + t[3] for t in poses)
            span_y = max(t[2] + t[4] for t in poses)
            leader = next(t for t in poses if t[0] == labels[-1])
            flip_x = 2*leader[1] + leader[3] > span_x
            flip_y = 2*leader[2] + leader[4] > span_y
            if flip_x:
                for t in poses:
                    t[1] = span_x - t[1] - t[3]
            if flip_y:
                for t in poses:
                    t[2] = span_y - t[2] - t[4]
        by_label = {t[0]: t for t in poses}
        for k, (x, y, rotation) in zip(labels, tile_vars):
            _, X, Y, W, H = by_label[k]
            model.add_hint(x, min(X, side - W))
            model.add_hint(y, min(Y, side - H))
            model.add_hint(rotation, W - k)
    return model, tile_vars


def run(side, labels, roots, seconds, workers, hint=None, symmetry=True):
    model, variables = encode(side, labels, roots, hint, symmetry)
    valid = model.validate()
    if valid:
        raise ValueError(valid)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = workers
    status = solver.solve(model)
    result = {"side": side, "status": solver.status_name(status), "branches": solver.num_branches,
              "conflicts": solver.num_conflicts, "wallSeconds": solver.wall_time}
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        board = []
        for k, (x, y, rotation) in zip(labels, variables):
            r = solver.value(rotation)
            board.append([k, solver.value(x), solver.value(y), k+r, k+1-r])
        validate(side, labels, board)
        result["board"] = board
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=1200)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--output", type=Path)
    opts = parser.parse_args()
    rec = read("optional-square-exclusion.json")
    ctl = rec["positiveControl"]
    control_labels = sorted(t[0] for t in ctl["coordinates"])
    validate(16, control_labels, ctl["coordinates"])
    control = run(16, control_labels, edge_bank(control_labels, ctl["coordinates"], 16),
                  15, 1, hint=ctl["coordinates"], symmetry=False)
    if "board" not in control:
        raise ValueError(f"16-square control failed: {control}")
    summary = read("refined-all-5045.json")
    initial = read("376-boundaries.json")
    goals = [initial[i] for i in summary["remainingRootIds"]]
    actual = run(376, rec["labels"], goals, opts.seconds, opts.workers,
                 hint=read("nearby-coordinate-boards.json")["boards"][1]["tiles"])
    result = json.dumps({"control": control, "actual": actual})
    if opts.output:
        opts.output.write_text(result + "\n")
    print(result)


if __name__ == "__main__":
    main()
