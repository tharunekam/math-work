"""Find and independently validate dense packings for a fixed 28/196 partition."""

import argparse
import json
import os
from pathlib import Path
import sys

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "n51-cpsat"))

from search import make_model, self_test
from validate import verify


def save(path, report):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(path)


class RecordPacking(cp_model.CpSolverSolutionCallback):
    def __init__(self, tiles, first, coordinates, options, output, report, phase):
        super().__init__()
        self.tiles = tiles
        self.first = first
        self.coordinates = coordinates
        self.options = options
        self.output = output
        self.report = report
        self.phase = phase
        self.complete = False

    def on_solution_callback(self):
        pieces = []
        for (k, board, width, height), active in self.options.items():
            if self.boolean_value(active):
                x, y = self.coordinates[k]
                pieces.append(dict(k=k, board=board, x=self.value(x), y=self.value(y),
                                   width=width, height=height))
        cells = verify(self.tiles, [196], pieces, allow_partial=True)
        missing = sorted(set(self.tiles) - {piece["k"] for piece in pieces})
        self.complete = not missing and cells == 196 * 196
        result = dict(cells_verified=cells, placed_tiles=len(pieces),
                      missing_tiles=missing, pieces=pieces, phase=self.phase,
                      complete=self.complete, wall_seconds=self.wall_time)
        if self.complete:
            complete = self.first + [dict(piece, board=1) for piece in pieces]
            result["complete_cells_verified"] = verify(list(range(1, 49)), [28, 196], complete)
            if result["complete_cells_verified"] != 39200:
                raise ValueError("Incorrect complete prefix witness")
            result["complete_placements"] = complete
        previous = self.report.get("best", {})
        if (cells, len(pieces)) >= (previous.get("cells_verified", -1), previous.get("placed_tiles", -1)):
            self.report["best"] = result
        self.report["improvements"].append(
            dict(phase=self.phase, cells=cells, placed_tiles=len(pieces),
                 wall_seconds=self.wall_time)
        )
        save(self.output, self.report)
        print(json.dumps(result), flush=True)
        if self.complete:
            self.stop_search()


def controls():
    self_test(True)
    model, coordinates, options = make_model([2, 5], [6], True, allow_partial=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 20
    solver.parameters.num_search_workers = 1
    status = solver.solve(model)
    assert status == cp_model.OPTIMAL, solver.response_stats()
    pieces = []
    for (k, board, width, height), active in options.items():
        if solver.boolean_value(active):
            x, y = coordinates[k]
            pieces.append(dict(k=k, board=board, x=solver.value(x), y=solver.value(y),
                               width=width, height=height))
    assert verify([2, 5], [6], pieces, allow_partial=True) == 30
    for invalid, partial in ((pieces + pieces, True), (pieces, False)):
        try:
            verify([2, 5], [6], invalid, allow_partial=partial)
        except ValueError:
            pass
        else:
            raise AssertionError("The placement verifier accepted an invalid fixture")
    return dict(exact_controls="passed", partial_optimal_cells=30,
                duplicate_rejection=True, complete_cover_requirement=True)


def normalize_corners(pieces, side):
    """Choose a square symmetry satisfying the solver's corner constraints."""
    for transpose in (False, True):
        for flip_x in (False, True):
            for flip_y in (False, True):
                transformed = []
                for piece in pieces:
                    x, y, width, height = (piece[key] for key in ("x", "y", "width", "height"))
                    if transpose:
                        x, y, width, height = y, x, height, width
                    if flip_x:
                        x = side - x - width
                    if flip_y:
                        y = side - y - height
                    transformed.append(dict(piece, board=0, x=x, y=y, width=width, height=height))
                corners = [p for p in transformed
                           if p["x"] in (0, side - p["width"])
                           and p["y"] in (0, side - p["height"])]
                if not corners:
                    return transformed
                largest = max(corners, key=lambda piece: piece["k"])
                if largest["x"] == largest["y"] == 0 and largest["width"] <= largest["height"]:
                    return transformed
    raise ValueError("Square normalization failed for a valid packing")


def hint_placements(model, coordinates, options, pieces, partial):
    selected = {p["k"]: p for p in pieces}
    for k, (x, y) in coordinates.items():
        if k in selected:
            model.add_hint(x, selected[k]["x"])
            model.add_hint(y, selected[k]["y"])
        elif partial:
            model.add_hint(x, 0)
            model.add_hint(y, 0)
    for (k, board, width, height), active in options.items():
        piece = selected.get(k)
        if piece is not None:
            matches = (board, width, height) == (piece["board"], piece["width"], piece["height"])
            model.add_hint(active, int(matches))
        elif partial:
            model.add_hint(active, 0)


def run_phase(tiles, first, args, report, partial):
    phase = "maximize_covered_area" if partial else "complete_with_hints"
    model, coordinates, options = make_model(tiles, [196], True, allow_partial=partial)
    hints = report.get("best", {}).get("pieces", [])
    cells = verify(tiles, [196], hints, allow_partial=True)
    if not partial and report.get("full_layout_hint"):
        hints = report["full_layout_hint"]["pieces"]
    hint_placements(model, coordinates, options, hints, partial)
    if partial and cells:
        model.add(sum(k * (k + 1) * active for (k, _, _, _), active in options.items()) >= cells)
    error = model.validate()
    if error:
        raise ValueError(error)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds if partial else args.repair_seconds
    if not partial and report.get("full_layout_hint"):
        solver.parameters.repair_hint = True
        solver.parameters.hint_conflict_limit = 20000
    solver.parameters.random_seed = args.seed + args.case
    available_workers = (len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity")
                         else (os.cpu_count() or 1))
    solver.parameters.num_search_workers = min(4, available_workers)
    solver.parameters.use_energetic_reasoning_in_no_overlap_2d = True
    solver.parameters.use_timetabling_in_no_overlap_2d = True
    callback = RecordPacking(tiles, first, coordinates, options, args.output, report, phase)
    status = solver.solve(model, callback)
    report["phases"].append(dict(
        phase=phase, status=solver.status_name(status), statistics=solver.response_stats(),
        wall_seconds=solver.wall_time, complete=callback.complete,
    ))
    if partial:
        report["phases"][-1]["objective"] = solver.objective_value
        report["phases"][-1]["objective_bound"] = solver.best_objective_bound
    save(args.output, report)
    print(json.dumps(report["phases"][-1]), flush=True)
    if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL, cp_model.UNKNOWN, cp_model.INFEASIBLE):
        raise RuntimeError("Unexpected solver status")
    return status, callback.complete


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", type=int, choices=range(7), required=True)
    parser.add_argument("--seconds", type=int, default=240)
    parser.add_argument("--repair-seconds", type=int, default=180)
    parser.add_argument("--seed", type=int, default=314229)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads((HERE / "cases.json").read_text())
    if data["N"] != 48 or data["total_area"] != 39200 or len(data["cases"]) != 7:
        raise ValueError("Unexpected case catalogue")
    case = data["cases"][args.case]
    first = [dict(k=k, board=0, x=x, y=y, width=w, height=h)
             for k, x, y, w, h in case["first_square"]["coordinates"]]
    labels = sorted(piece["k"] for piece in first)
    if case["first_square"]["side"] != 28 or case["remaining_square"]["side"] != 196:
        raise ValueError("Unexpected square dimensions")
    if sum(1 << (k - 1) for k in labels) != int(case["first_square"]["mask"], 16):
        raise ValueError("Incorrect fixed first inventory")
    if verify(labels, [28], first) != 784:
        raise ValueError("Incorrect fixed first board")
    tiles = sorted(set(range(1, 49)) - set(labels))
    if tiles != case["remaining_square"]["labels"]:
        raise ValueError("Incorrect complementary inventory")
    if sum(k * (k + 1) for k in tiles) != 196 * 196:
        raise ValueError("Incorrect complementary area")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    report = dict(N=48, sides=[28, 196], case=args.case,
                  first_square_mask=case["first_square"]["mask"],
                  controls=controls(), phases=[], improvements=[])
    seed_file = HERE / "ejection-1500.json"
    if seed_file.exists():
        seed = json.loads(seed_file.read_text())["results"][args.case]
        if seed["tiles"] != tiles or seed["first_mask"] != report["first_square_mask"]:
            raise ValueError("Seed coordinates belong to a different fixed partition")
        normalized = normalize_corners(seed["pieces"], 196)
        cells = verify(tiles, [196], normalized, allow_partial=True)
        if cells != seed["area"]:
            raise ValueError("The seed placement's reported area differs from its verified cells")
        report["best"] = dict(cells_verified=cells, placed_tiles=len(normalized),
                              missing_tiles=seed["missing"], pieces=normalized,
                              phase="verified_geometric_seed", complete=False)
        report["seed_receipt"] = "809db875d7eaa4d97f6acf4e88705950f3e7ec28"
    layout_name = f"floorplan/{report['first_square_mask']}-288000.json"
    layout_file = HERE / layout_name
    if layout_file.exists():
        layout = json.loads(layout_file.read_text())
        width, height = layout["bestBox"]
        pieces = [dict(k=k, board=0, x=x, y=y, width=w, height=h)
                  for k, x, y, w, h in layout["coordinates"]]
        if sorted(p["k"] for p in pieces) != tiles or any(
                p["x"] + p["width"] > width or p["y"] + p["height"] > height for p in pieces):
            raise ValueError("The full packing does not match the complementary labels and box")
        if verify(tiles, [max(width, height)], pieces, allow_partial=True) != 196 * 196:
            raise ValueError("The full packing failed its independent cell check")
        projected = [dict(p, x=min(p["x"], 196 - p["width"]), y=min(p["y"], 196 - p["height"]))
                     for p in pieces]
        report["full_layout_hint"] = dict(input=layout_name, verified_box=[width, height],
                                        pieces=normalize_corners(projected, 196))
    save(args.output, report)
    status, complete = run_phase(tiles, first, args, report, partial=True)
    if status == cp_model.INFEASIBLE and "seed_receipt" in report:
        raise RuntimeError("The optional model rejected a verified geometric seed")
    if status == cp_model.OPTIMAL and not complete:
        complete_score = 196 * 196 * (len(tiles) + 1) + len(tiles)
        if report["phases"][-1]["objective_bound"] >= complete_score:
            raise RuntimeError("Optimal result lacks a validated full witness or strict upper bound")
        report["computationally_excluded_fixed_partition"] = True
    elif not complete:
        run_phase(tiles, first, args, report, partial=False)
    save(args.output, report)


if __name__ == "__main__":
    main()
