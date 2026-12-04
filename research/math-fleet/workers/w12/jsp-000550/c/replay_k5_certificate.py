#!/usr/bin/env python3
"""Replay the bounded k=5 theorem in an empty temporary local module directory."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

BASE_MODULES = (
    "CenteredFive", "CenteredFiveBound", "IntervalDefect", "CollisionApproximation",
    "DeterminantStrip", "ExactScaleList", "DyadicCoverage", "DyadicSegments",
)
RATIO_MODULES = tuple(
    f"DyadicRatio{a}To{b}"
    for a, b in ((1,2), (1,3), (1,4), (1,6), (1,12), (2,3), (3,4))
)
MODULES = BASE_MODULES + RATIO_MODULES + ("FiveDenominator60",)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True,
                        help="Directory holding the certificate's Lean sources")
    parser.add_argument("--centered-five", type=Path,
                        help="Optional alternate path for CenteredFive.lean")
    parser.add_argument("--runner", type=Path, required=True,
                        help="Path to runtime-audit/run_lean.py with the shared lock")
    parser.add_argument("--out", type=Path, required=True, help="Destination replay report")
    args = parser.parse_args()
    sources = {m: args.source_dir / (m+".lean") for m in MODULES}
    if args.centered_five:
        sources["CenteredFive"] = args.centered_five
    runner = args.runner.resolve(strict=True)
    rows = []
    status = 0
    with tempfile.TemporaryDirectory(prefix="jsp550-k5-") as working:
        wd = Path(working)
        for name in MODULES:
            src = wd / (name + ".lean")
            shutil.copyfile(sources[name], src)
            obj = src.with_suffix(".olean")
            cmd = ["timeout", "150s", sys.executable, str(runner), str(src), "-o", str(obj)]
            run = subprocess.run(cmd, capture_output=True, text=True)
            busy_retries = 0
            while run.returncode == 75:
                busy_retries += 1
                print(name, "waiting for the shared runtime lock", flush=True)
                run = subprocess.run(cmd, capture_output=True, text=True)
            receipt_file = src.with_suffix(".lean.receipt.json")
            if not receipt_file.exists():
                status = run.returncode or 1
                rows.append({"module": name, "source_sha256": digest(src), "exit_code": status,
                             "log": run.stdout + run.stderr, "kernel_receipt_written": False})
                print(name, status, flush=True)
                break
            receipt = json.loads(receipt_file.read_text())
            if receipt["source_sha256_before"] != digest(src) or receipt["source_sha256_after"] != digest(src):
                raise RuntimeError(f"Source changed during checking: {name}")
            row = {"module": name, "source_sha256": digest(src), "exit_code": run.returncode,
                   "runtime_lock_busy_retries": busy_retries,
                   "lean_version": receipt["lean_version"],
                   "formal_conjectures_commit": receipt["formal_conjectures_commit"],
                   "mathlib_commit": receipt["mathlib_commit"],
                   "started_at": receipt["started_at"], "finished_at": receipt["finished_at"],
                   "log": src.with_suffix(".lean.log").read_text()}
            if obj.exists():
                row["olean_sha256"] = digest(obj)
            print(name, run.returncode, flush=True)
            rows.append(row)
            if run.returncode:
                status = run.returncode
                break
    args.out.write_text(json.dumps({"complete": status == 0 and len(rows) == len(MODULES),
                                    "modules": rows}, indent=2)+"\n")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
