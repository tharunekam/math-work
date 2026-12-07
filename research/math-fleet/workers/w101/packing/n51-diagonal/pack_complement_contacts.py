"""Search exact complements of the W101 catalogue anchors.

Each tile has one mandatory rectangle with variable orientation. For every
nonboundary edge the neighbouring cells at both ends must belong to tiles
that end flush on that edge. These contact constraints are necessary for
every integral tiling and do not prescribe a contact graph.
"""

import argparse
import json
import sys
from pathlib import Path

import ortools
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "n51-cpsat"))
from validate import verify


def equality(model, variable, value, name):
    flag = model.new_bool_var(name)
    model.add(variable == value).only_enforce_if(flag)
    model.add(variable != value).only_enforce_if(flag.Not())
    return flag


def pack(labels, side, seconds, seed):
    assert len(labels) == len(set(labels))
    assert sum(k * (k + 1) for k in labels) == side * side
    model = cp_model.CpModel()
    tiles = []
    xs, ys = [], []
    for k in labels:
        width = model.new_int_var(k, k + 1, f"width_{k}")
        height = model.new_int_var(k, k + 1, f"height_{k}")
        model.add(width + height == 2 * k + 1)
        x = model.new_int_var(0, side - k, f"x_{k}")
        y = model.new_int_var(0, side - k, f"y_{k}")
        right = model.new_int_var(k, side, f"right_{k}")
        top = model.new_int_var(k, side, f"top_{k}")
        xs.append(model.new_interval_var(x, width, right, f"xi_{k}"))
        ys.append(model.new_interval_var(y, height, top, f"yi_{k}"))
        tiles.append((k, x, right, y, top, width, height))
    model.add_no_overlap_2d(xs, ys)
    model.add_cumulative(xs, [t[6] for t in tiles], side)
    model.add_cumulative(ys, [t[5] for t in tiles], side)

    corner_ranks = [[] for _ in range(4)]
    for i, (k, x, right, y, top, width, height) in enumerate(tiles):
        faces = [(x, 0, 2, y, top, 3, 4), (right, side, 1, y, top, 3, 4),
                 (y, 0, 4, x, right, 1, 2), (top, side, 3, x, right, 1, 2)]
        boundary = []
        for d, (edge, outer, opposite, lo, hi, tlo, thi) in enumerate(faces):
            on_border = equality(model, edge, outer, f"border_{k}_{d}")
            boundary.append(on_border)
            for end, cell in enumerate([lo, hi - 1]):
                choices = [on_border]
                for j, other in enumerate(tiles):
                    if j == i:
                        continue
                    hit = model.new_bool_var(f"n_{k}_{d}_{end}_{other[0]}")
                    model.add(edge == other[opposite]).only_enforce_if(hit)
                    model.add(other[tlo] <= cell).only_enforce_if(hit)
                    model.add(cell < other[thi]).only_enforce_if(hit)
                    choices.append(hit)
                model.add_exactly_one(choices)
        left, east, bottom, north = boundary
        for c, (h, v) in enumerate(((left, bottom), (east, bottom),
                                     (left, north), (east, north))):
            flag = model.new_bool_var(f"corner_{k}_{c}")
            model.add_bool_and([h, v]).only_enforce_if(flag)
            model.add_bool_or([h.Not(), v.Not(), flag])
            corner_ranks[c].append((k, flag))
            if c == 0:
                model.add(width == k).only_enforce_if(flag)
    ranks = []
    for terms in corner_ranks:
        model.add_exactly_one([flag for _, flag in terms])
        ranks.append(sum(k * flag for k, flag in terms))
    for rank in ranks[1:]:
        model.add(ranks[0] >= rank)

    error = model.validate()
    if error:
        raise ValueError(error)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = seed
    solver.parameters.use_energetic_reasoning_in_no_overlap_2d = True
    solver.parameters.use_timetabling_in_no_overlap_2d = True
    status = solver.solve(model)
    result = {"status": solver.status_name(status), "seed": seed,
              "time_budget_seconds": seconds, "solver": ortools.__version__,
              "tiles": labels, "side": side, "stats": solver.response_stats()}
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        placements = [{"k": k, "board": 0, "x": solver.value(x), "y": solver.value(y),
                       "width": solver.value(w), "height": solver.value(h)}
                      for k, x, _, y, _, w, h in tiles]
        result["cells_verified"] = verify(labels, [side], placements)
        result["pieces"] = placements
    elif status not in (cp_model.INFEASIBLE, cp_model.UNKNOWN):
        raise RuntimeError(result)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", required=True, type=int)
    parser.add_argument("--seconds", default=300, type=int)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    assert pack(list(range(2, 8)) + [9], 16, 20, 9)["cells_verified"] == 256
    assert pack([2, 5], 6, 5, 5)["status"] == "INFEASIBLE"
    source = json.loads((HERE / "n48-seven140-catalogue-completions-through126.json").read_text())
    cases = [(row["anchor"], case) for row in source["candidateResiduals"]
             for case in row["remainingWithAtMost38Labels"]]
    anchor, case = cases[args.case]
    n = case["n"]
    mask = int(case["mask"], 16)
    labels = [k for k in range(1, n + 1) if mask >> (k - 1) & 1]
    assert len(labels) == case["count"]
    result = pack(labels, case["side"], args.seconds, 100 * n + anchor)
    result.update(prefix=n, anchor=anchor, complementary_mask=case["mask"],
                  companion_catalogue_masks=case["catalogue"])
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
