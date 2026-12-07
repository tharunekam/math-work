"""Translate a heuristic selection back into the original geometry and audit it."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    p = argparse.ArgumentParser()
    p.add_argument("replay", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("solver_result", type=Path)
    p.add_argument("--seed", type=int, required=True)
    args = p.parse_args()
    directory = args.replay.resolve()
    lines = args.solver_result.read_text().splitlines()
    base, step, covered = map(int, lines[0].split())
    chosen = {tuple(map(int,row.split())) for row in lines[1:]}
    assert len(chosen) == len(lines) - 1
    row_file = directory / "current-913-marks.tsv"
    groups = {}
    with row_file.open() as file:
        for row in csv.DictReader(file, delimiter="\t"):
            mark = int(row["host"]), int(row["quad"])
            if mark in chosen and row["result"] in ("unknown","witness"):
                group = int(row["group"])
                assert group not in groups
                groups[group] = mark
    assert set(groups.values()) == chosen and len(groups) == covered
    fixed = json.loads((directory / f"singleton-base-{base}.json").read_text())
    assert {tuple(x) for x in fixed["chosen_by_group"].values()} <= chosen
    result = {
        "sample": 323,
        "conditions": ["D112=1637", "maximal marked pivot 913"],
        "status": "partial native packing",
        "chosen_by_group": dict(sorted(groups.items())),
        "covered": covered,
        "anchor_base": base,
        "seed": args.seed,
        "construction_step": step,
        "mark_file_sha256": hashlib.sha256(row_file.read_bytes()).hexdigest(),
    }
    with tempfile.TemporaryDirectory() as tmp:
        receipt = Path(tmp) / "selection.json"
        receipt.write_text(json.dumps(result))
        auditor = Path(__file__).resolve().with_name("verify-native-selection.py")
        raw = subprocess.check_output([sys.executable, str(auditor), str(receipt)],cwd=directory)
        result["original_geometry_audit"] = json.loads(raw)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k:v for k,v in result["original_geometry_audit"].items() if k != "short_axes"}))


if __name__ == "__main__":
    main()
