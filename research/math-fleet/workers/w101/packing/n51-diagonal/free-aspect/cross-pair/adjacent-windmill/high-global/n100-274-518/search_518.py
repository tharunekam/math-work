"""Seek an exact 518-square for the verified complementary inventory of N=100."""

import argparse
import json
from pathlib import Path

import ortools
from ortools.sat.python import cp_model
from search import make_model, self_test
from search_partial import hint_placements, normalize_corners
from validate import verify

HERE = Path(__file__).resolve().parent


def load_instance():
    first = json.loads((HERE / "exact-first-square-274.json").read_text())
    warm = json.loads((HERE / "cp-seed.json").read_text())
    first_layout = [dict(k=k, x=x, y=y, width=w, height=h, board=0)
                    for k, x, y, w, h in first["tiles"]]
    if verify(first["labels"], [274], first_layout) != 75076:
        raise ValueError("First square mismatch")
    labels = sorted(set(range(1, 101)) - set(first["labels"]))
    raw = warm["poses"]
    if len(raw) != 50 or sorted(p[0] for p in raw) != labels:
        raise ValueError("Incorrect remaining labels")
    overlap = 0
    for i, (k, x, y, w, h) in enumerate(raw):
        if (min(w, h), max(w, h)) != (k, k+1) or min(x, y) < 0 or max(x+w, y+h) > 518:
            raise ValueError("Invalid complementary seed pose")
        for _, u, v, a, b in raw[:i]:
            overlap += max(0, min(x+w, u+a)-max(x, u))*max(0, min(y+h, v+b)-max(y, v))
    if overlap != warm["verifiedOverlap"]:
        raise ValueError("Incorrect seed intersection count")
    hints = normalize_corners(
        [dict(k=k, board=0, x=x, y=y, width=w, height=h) for k,x,y,w,h in raw], 518)
    return first_layout, labels, hints, overlap


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=300)
    args = parser.parse_args()
    first, labels, hints, overlap = load_instance()
    self_test(True)
    report = dict(N=100, sides=[274, 518], ortools=ortools.__version__, seedOverlap=overlap,
                  firstCells=75076, results=[])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for index, radius in enumerate([12, 36, None]):
        model, coordinate, options = make_model(labels, [518], True)
        hint_placements(model, coordinate, options, hints, False)
        if radius is not None:
            for p in hints:
                for variable, value in zip(coordinate[p["k"]], (p["x"], p["y"])):
                    model.add(variable >= value-radius)
                    model.add(variable <= value+radius)
        solver = cp_model.CpSolver()
        params = solver.parameters
        params.max_time_in_seconds = args.seconds
        params.num_search_workers = 4
        params.random_seed = 274518+index
        params.use_energetic_reasoning_in_no_overlap_2d = True
        params.use_timetabling_in_no_overlap_2d = True
        params.repair_hint = True
        params.hint_conflict_limit = 50000
        status = solver.solve(model)
        row = dict(radius=radius, status=solver.status_name(status), stats=solver.response_stats())
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            last = [dict(k=k, board=1, x=solver.value(coordinate[k][0]),
                         y=solver.value(coordinate[k][1]), width=w, height=h)
                    for (k, _, w, h), flag in options.items() if solver.boolean_value(flag)]
            row["coordinates"] = first+last
            row["completeCells"] = verify(list(range(1, 101)), [274,518], first+last)
            if row["completeCells"] != 343400:
                raise ValueError("Complete prefix area mismatch")
        elif status not in (cp_model.INFEASIBLE, cp_model.UNKNOWN):
            raise ValueError(row)
        report["results"].append(row)
        args.output.write_text(json.dumps(report, indent=2)+"\n")
        print(json.dumps(row), flush=True)
        if "coordinates" in row:
            break


if __name__ == "__main__":
    main()
