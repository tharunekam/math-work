"""Find an exact 470 x 332 packing using the certified left and right wall orders."""
import argparse
import json
import sys
from pathlib import Path

import ortools
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "native-cp"))
from rect_cp import replay

CONTROLS = json.loads('''[{"input":{"width":24,"height":47,"labels":[2,3,5,6,7,8,9,10,11,12,13,15]},"left":[16,23,13,14],"right":[19,10,1,2,21,9],"poses":[[11,0,0,11,12],[12,11,0,13,12],[15,0,12,16,15],[8,16,12,8,9],[5,16,21,5,6],[2,21,21,3,2],[3,21,23,3,4],[9,0,27,10,9],[10,0,36,10,11],[13,10,27,14,13],[6,10,40,6,7],[7,16,40,8,7]],"expected":"feasible"},{"input":{"width":24,"height":47,"labels":[2,3,5,6,7,8,9,10,11,12,13,15]},"left":[16,23,13,14],"right":[19,10,1,21,2,9],"expected":"infeasible"}]''')


def read(name):
    return json.loads((HERE / name).read_text())


def wall_rows(orders, labels, height):
    rows = []
    for root, order in orders:
        row = [0] * len(labels)
        y = 0
        for code in order:
            i, turn = divmod(code, 2)
            if row[i]:
                raise ValueError("Repeated tile in a wall")
            row[i] = 1 + 2 * y + turn
            y += labels[i] + 1 - turn
        if y != height:
            raise ValueError("Incorrect wall height")
        rows.append(row + [root])
    return rows


def solve(case, left, right, excluded, hints, seconds, workers):
    width, height, labels = case["width"], case["height"], case["labels"]
    if sum(k * (k + 1) for k in labels) != width * height:
        raise ValueError("Area mismatch")
    model = cp_model.CpModel()
    x_intervals, y_intervals, widths, heights = [], [], [], []
    poses, west, east = [], [], []
    for k in labels:
        turn = model.new_bool_var(f"rotate_{k}")
        x = model.new_int_var(0, width - k, f"x_{k}")
        y = model.new_int_var(0, height - k, f"y_{k}")
        ex = model.new_int_var(k, width, f"right_{k}")
        ey = model.new_int_var(k, height, f"top_{k}")
        dx, dy = k + turn, k + 1 - turn
        x_intervals.append(model.new_interval_var(x, dx, ex, f"horizontal_{k}"))
        y_intervals.append(model.new_interval_var(y, dy, ey, f"vertical_{k}"))
        widths.append(dx)
        heights.append(dy)
        poses.append((x, y, turn))
        for coord, edge, table, name in ((x, 0, west, "west"), (ex, width, east, "east")):
            hit = model.new_bool_var(f"{name}_{k}")
            model.add(coord == edge).only_enforce_if(hit)
            model.add(coord != edge).only_enforce_if(hit.Not())
            entry = model.new_int_var(0, 2 * height + 1, f"{name}_offset_{k}")
            model.add(entry == 1 + 2 * y + turn).only_enforce_if(hit)
            model.add(entry == 0).only_enforce_if(hit.Not())
            table.append(entry)
    model.add_no_overlap_2d(x_intervals, y_intervals)
    model.add_cumulative(x_intervals, heights, height)
    model.add_cumulative(y_intervals, widths, width)
    keys = []
    for table, orders, name in ((west, left, "left"), (east, right, "right")):
        indices = [root for root, _ in orders]
        root = model.new_int_var(min(indices), max(indices), name + "_root")
        model.add_allowed_assignments(table + [root], wall_rows(orders, labels, height))
        keys.append(root)
    if excluded:
        model.add_forbidden_assignments(keys, excluded + [[b, a] for a, b in excluded])
    by_label = {t[0]: t for t in hints}
    for k, (x, y, turn) in zip(labels, poses):
        if k in by_label:
            _, x0, y0, w, _ = by_label[k]
            model.add_hint(x, x0)
            model.add_hint(y, y0)
            model.add_hint(turn, w - k)
    error = model.validate()
    if error:
        raise ValueError(error)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = 314229
    status = solver.solve(model)
    result = {"status":solver.status_name(status), "ortools":ortools.__version__,
              "wallSeconds":solver.wall_time, "branches":solver.num_branches,
              "conflicts":solver.num_conflicts, "secondsLimit":seconds, "workers":workers,
              "leftOrders":len(left), "rightOrders":len(right)}
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        board = []
        for k, (x, y, turn) in zip(labels, poses):
            r = solver.value(turn)
            board.append([k, solver.value(x), solver.value(y), k+r, k+1-r])
        result["tiles"] = board
        result["rasterizedCells"] = replay(board, width, height, labels)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--seconds", type=int, default=1500)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    checks = []
    for c in CONTROLS:
        result = solve(c["input"], [[0, c["left"]]], [[0, c["right"]]], [],
                       c.get("poses", []), 30, 1)
        accepted = ("FEASIBLE", "OPTIMAL") if c["expected"] == "feasible" else ("INFEASIBLE",)
        if result["status"] not in accepted:
            raise RuntimeError(result)
        checks.append(result)
    (args.output / "controls.json").write_text(json.dumps(checks, indent=2) + "\n")
    board = read("owner1-470-by-332-frontier.json")["input"]
    census = read("owner1-470-by-332-skyline-65000.json")
    left = [[root, order] for root, order, status, _ in census["rows"] if status == "deferred"]
    right = left + [[root, list(reversed(order))] for root, order in left]
    shallow = read("owner1-470-by-332-pairs-2200.json")
    deep = read("owner1-470-by-332-pairs-16000.json")
    pairs = [[a,b] for a,b,status,_,_ in shallow["forward"] + shallow["reverseOnForwardDeferrals"]
             if status == "excluded"]
    pairs += [[a,b] for a,b,_,status,_ in deep["results"] if status == "excluded"]
    if (len(left), len(right), len({tuple(p) for p in pairs})) != (878, 1756, 44):
        raise ValueError("Unexpected ordered wall dataset")
    hints = read("owner1-470-by-332-partial-coordinates.json")["highestCount"]["tiles"]
    outcome = solve(board, left, right, pairs, hints, args.seconds, args.workers)
    (args.output / "result.json").write_text(json.dumps(outcome, indent=2) + "\n")
    print(json.dumps(outcome), flush=True)


if __name__ == "__main__":
    main()
