"""Exact two-dimensional searches for three paired-domino complements.

Every positive is independently checked as dominoes, then doubled and split into
the complete original oblong prefix. UNKNOWN and partial placements leave the
existence problem open.
"""

import argparse
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "n51-cpsat"))

from ortools.sat.python import cp_model
from search import make_model, self_test, solve
from validate import verify


def placements(board, index=0):
    return [
        dict(k=k, board=index, x=x, y=y, width=width, height=height)
        for k, x, y, width, height in board["tiles"]
    ]


def oblongs_from_dominoes(pieces):
    """Double each rectangle and cut its long side at lengths 2k-1 and 2k+1."""
    result = []
    for piece in pieces:
        k = piece["k"]
        x, y = 2 * piece["x"], 2 * piece["y"]
        board = piece["board"]
        if piece["width"] == k:
            result.extend([
                dict(k=2 * k - 1, board=board, x=x, y=y,
                     width=2 * k, height=2 * k - 1),
                dict(k=2 * k, board=board, x=x, y=y + 2 * k - 1,
                     width=2 * k, height=2 * k + 1),
            ])
        else:
            result.extend([
                dict(k=2 * k - 1, board=board, x=x, y=y,
                     width=2 * k - 1, height=2 * k),
                dict(k=2 * k, board=board, x=x + 2 * k - 1, y=y,
                     width=2 * k + 1, height=2 * k),
            ])
    return result


def solve_partial_control(tiles, sides, *, stripes, tile_kind, expected_cells):
    model, coordinates, options = make_model(
        tiles, sides, stripes, allow_partial=True, tile_kind=tile_kind
    )
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 30
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 1
    status = solver.solve(model)
    if status != cp_model.OPTIMAL:
        raise AssertionError(solver.response_stats())
    pieces = []
    for (k, board, width, height), active in options.items():
        if solver.boolean_value(active):
            x, y = coordinates[k]
            pieces.append(dict(k=k, board=board, x=solver.value(x),
                               y=solver.value(y), width=width, height=height))
    cells = verify(tiles, sides, pieces, allow_partial=True, tile_kind=tile_kind)
    if cells != expected_cells:
        raise AssertionError((tile_kind, cells, expected_cells, pieces))
    return dict(tile_kind=tile_kind, stripes=stripes, status=solver.status_name(status),
                cells_verified=cells, pieces=pieces, stats=solver.response_stats())


def controls(fixture):
    reports = []
    pieces = placements(fixture)
    labels = sorted(piece["k"] for piece in pieces)
    assert verify(labels, [48], pieces, tile_kind="domino") == 2304
    raw = oblongs_from_dominoes(pieces)
    raw_labels = sorted(piece["k"] for piece in raw)
    assert verify(raw_labels, [96], raw) == 9216
    # Check both color-constraint modes and preserve the existing raw-oblong entry points.
    for stripes in (False, True):
        self_test(stripes)
        positive = solve(labels, [48], seed=1, seconds=45, stripes=stripes,
                         workers=1, tile_kind="domino")
        assert positive.get("cells_verified") == 2304, positive
        assert verify(raw_labels, [96], oblongs_from_dominoes(positive["pieces"])) == 9216
        reports.append(positive)
        for sides in ([10], [6, 8]):
            negative = solve([3, 4, 5], sides, seed=1, seconds=20, stripes=stripes,
                             workers=1, tile_kind="domino")
            assert negative["status"] == "INFEASIBLE", negative
            reports.append(negative)
        reports.append(solve_partial_control(
            [2, 5], [6], stripes=stripes, tile_kind="oblong", expected_cells=30
        ))
        reports.append(solve_partial_control(
            [3, 4, 5], [10], stripes=stripes, tile_kind="domino", expected_cells=82
        ))
    return reports


def verify_complete_case(case, result):
    first = placements(case["first"])
    second = [dict(piece, board=1) for piece in result["pieces"]]
    pieces = first + second
    prefix = list(range(1, case["prefix"] + 1))
    sides = [case["first"]["side"], case["side"]]
    domino_cells = verify(prefix, sides, pieces, tile_kind="domino")
    raw = oblongs_from_dominoes(pieces)
    raw_prefix = list(range(1, 2 * case["prefix"] + 1))
    raw_sides = [2 * side for side in sides]
    raw_cells = verify(raw_prefix, raw_sides, raw)
    return dict(prefix=2 * case["prefix"], sides=raw_sides, pieces=raw,
                domino_cells_verified=domino_cells, cells_verified=raw_cells)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=240)
    parser.add_argument("--seed", type=int, default=314229)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    inputs = json.loads(Path(__file__).with_name("cases.json").read_text())
    report = dict(controls=controls(inputs["fixture"]), cases=[])
    args.output.parent.mkdir(parents=True, exist_ok=True)

    def save():
        args.output.write_text(json.dumps(report, indent=2) + "\n")

    save()
    workers = min(4, len(os.sched_getaffinity(0)))
    for index, case in enumerate(inputs["cases"]):
        first_pieces = placements(case["first"])
        first_labels = sorted(piece["k"] for piece in first_pieces)
        verify(first_labels, [case["first"]["side"]], first_pieces, tile_kind="domino")
        residual = sorted(set(range(1, case["prefix"] + 1)) - set(first_labels))
        if residual != case["residual"]:
            raise AssertionError("The supplied residual inventory differs from the complement")
        result = solve(
            residual, [case["side"]], seed=args.seed + index,
            seconds=args.seconds, stripes=True, workers=workers, trace=True,
            tile_kind="domino",
        )
        result["name"] = case["name"]
        if "pieces" in result:
            result["complete_oblong_prefix"] = verify_complete_case(case, result)
        report["cases"].append(result)
        save()
        print(json.dumps(dict(case=case["name"], status=result["status"],
                              cells_verified=result.get("cells_verified"))), flush=True)


if __name__ == "__main__":
    main()
