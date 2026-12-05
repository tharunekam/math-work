"""Search the seven fixed 28/196 partitions with the existing exact coordinate model."""

import argparse
import json
import os
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "n51-cpsat"))

from search import self_test, solve
from validate import verify


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=240)
    parser.add_argument("--seed", type=int, default=314229)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads((HERE / "cases.json").read_text())
    if data["N"] != 48 or data["total_area"] != 39200 or len(data["cases"]) != 7:
        raise ValueError("Unexpected case catalogue")
    full_labels = list(range(1, 49))
    known = []
    for case in data["cases"]:
        first = case["first_square"]
        remaining = case["remaining_square"]
        pieces = [
            dict(k=k, board=0, x=x, y=y, width=width, height=height)
            for k, x, y, width, height in first["coordinates"]
        ]
        labels = sorted(piece["k"] for piece in pieces)
        if first["side"] != 28 or remaining["side"] != 196:
            raise ValueError("Unexpected square dimensions")
        if verify(labels, [28], pieces) != 784:
            raise ValueError("Incorrect first board")
        complement = sorted(set(full_labels) - set(labels))
        first_mask = sum(1 << (k - 1) for k in labels)
        complement_mask = sum(1 << (k - 1) for k in complement)
        if first_mask != int(first["mask"], 16):
            raise ValueError("Incorrect first inventory")
        if complement != remaining["labels"] or complement_mask != int(remaining["mask"], 16):
            raise ValueError("Incorrect complementary inventory")
        if sum(k * (k + 1) for k in complement) != 196 * 196:
            raise ValueError("Incorrect complementary area")
        known.append((first["mask"], complement, pieces))

    self_test(True)
    workers = min(4, len(os.sched_getaffinity(0)))
    receipt = {
        "N": 48,
        "sides": [28, 196],
        "known_first_board_count": len(known),
        "known_first_board_cells": 7 * 784,
        "controls": "Existing 16-square positive and single- and two-board negative controls passed.",
        "results": [],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    start = time.monotonic()
    for index, (mask, remaining, first) in enumerate(known):
        result = solve(
            remaining, [196], seed=args.seed + index, seconds=args.seconds,
            stripes=True, workers=workers
        )
        result["first_square_mask"] = mask
        if result["status"] in ("FEASIBLE", "OPTIMAL"):
            pieces = first + [dict(piece, board=1) for piece in result["pieces"]]
            result["complete_cells_verified"] = verify(full_labels, [28, 196], pieces)
            if result["complete_cells_verified"] != 39200:
                raise ValueError("Incorrect complete prefix")
            result["complete_placements"] = pieces
        receipt["results"].append(result)
        receipt["elapsed_seconds"] = time.monotonic() - start
        args.output.write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(result), flush=True)
        if "complete_placements" in result:
            break


if __name__ == "__main__":
    main()
