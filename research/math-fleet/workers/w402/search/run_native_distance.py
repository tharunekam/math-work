"""Run the pinned ordinary Lean kernel on one remaining short-distance graph case."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from paired_distance import prepare
from run_native_nine import run_command, write_json


def main(worker, replay, mathlib, lean_bin, distance):
    receipts = replay / "receipts"
    receipts.mkdir(parents=True, exist_ok=True)
    record, reconstructed = prepare(worker, replay, distance)
    write_json(receipts / "source-reproduction.json", reconstructed)
    write_json(receipts / "case.json", record)
    suffix = ".exe" if os.name == "nt" else ""
    lean = lean_bin / ("lean" + suffix)
    lake = lean_bin / ("lake" + suffix)
    environment = dict(os.environ)
    environment["PATH"] = str(lean_bin) + os.pathsep + environment["PATH"]
    version = subprocess.check_output([lean, "--version"], env=environment).decode()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unexpected Lean compiler")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib).decode().strip()
    if revision != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("unexpected Mathlib revision")
    context = {
        "worker_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worker).decode().strip(),
        "mathlib_commit": revision,
        "lean_version": version,
        "distance": distance,
        "sources": record,
    }
    write_json(receipts / "context.json", context)
    print("W402_NATIVE_CONTEXT " + json.dumps(context, sort_keys=True), flush=True)
    core = replay / (record["core_module"] + ".lean")
    imports = re.findall(r"^import (Mathlib\.\S+)$", core.read_text(encoding="utf-8"), re.M)
    if not imports:
        raise ValueError("missing Mathlib dependencies")
    cached = run_command([lake, "exe", "cache", "get", *imports],
                         mathlib, receipts / "cache.log", 1800, environment)
    if cached:
        return cached
    lean_path = subprocess.check_output(
        [lake, "env", "python3" if os.name != "nt" else "python", "-c",
         "import os; print(os.environ['LEAN_PATH'])"], cwd=mathlib,
        env=environment).decode().strip()
    environment["LEAN_PATH"] = str(replay) + os.pathsep + lean_path
    for module, timeout in (
        (record["core_module"], 1800),
        (record["sample_module"], 600),
        (record["module"], 7200),
    ):
        output = receipts / (module + ".log")
        status = run_command([lean, "-j1", "-o", module + ".olean", module + ".lean"],
                             replay, output, timeout, environment)
        receipt = json.loads(output.with_suffix(".command.json").read_bytes())
        print("W402_NATIVE_COMMAND " + json.dumps(receipt, sort_keys=True), flush=True)
        if status:
            return status
        obj = {
            "source_sha256": hashlib.sha256((replay / (module + ".lean")).read_bytes()).hexdigest(),
            "olean_sha256": hashlib.sha256((replay / (module + ".olean")).read_bytes()).hexdigest(),
            "exit": 0,
        }
        write_json(receipts / (module + ".object.json"), obj)
        print("W402_NATIVE_OBJECT " + module + " " + json.dumps(obj, sort_keys=True), flush=True)
    log = (receipts / (record["module"] + ".log")).read_text(encoding="utf-8")
    name = "Erdos64BoundedCycles.LocalDistance" + str(distance) + ".complete"
    matches = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", log, re.S)
    if len(matches) != 1:
        raise ValueError("missing complete-theorem axiom audit")
    axioms = {word.strip() for word in matches[0].split(",") if word.strip()}
    if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError("unexpected axiom dependency")
    accepted = {**context, "axioms": sorted(axioms), "exit": 0}
    write_json(receipts / "accepted.json", accepted)
    print("W402_NATIVE_ACCEPTED " + json.dumps(accepted, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("replay", type=Path)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("lean_bin", type=Path)
    parser.add_argument("distance", type=int, choices=range(2, 9))
    args = parser.parse_args()
    raise SystemExit(main(args.worker.resolve(), args.replay.resolve(),
                          args.mathlib.resolve(), args.lean_bin.resolve(), args.distance))
