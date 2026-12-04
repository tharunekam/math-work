"""Check one full five-row wheel from the frozen statement and archived grouped certificate."""

import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = HERE.parent
PHASES = ("support", "base1", "base2", "factors", "lifts1", "lifts2", "assemble")
INPUTS = (
    ("lean/registered-statement.lean", "0272067ceb5dbe22f40398c65439db9d639994f3", "OMAStatements/S_oeis_a154404"),
    ("lean/ResidualCertificate.lean", "2f1304de2d68befd01213f4015289701c083ba09", "ResidualCertificate"),
    ("lean/BoundedCount.lean", "5ba1668f320c5ae41bb49189072d93c4c7db04b5", "BoundedCount"),
    ("lean/WitnessLower.lean", "0e70bc9c1d5ce91d690a6e91c7818dcbae5ca7e8", "WitnessLower"),
    ("two-row/FiniteRowCover.lean", "7e7df6025b540bb5770193c8dc5b19ea98362c4b", "FiniteRowCover"),
    ("lifted-row/LiftedRowCover.lean", "d043b784b4fbc9d948ededf4ea3763719171d41a", "LiftedRowCover"),
    ("five-row/PartialRowCover.lean", "5426b9ce06a9c4d8c01727e0faa582ef6d5ee37c", "PartialRowCover"),
)


def pinned(path, expected):
    data = path.read_bytes()
    actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if actual != expected:
        raise ValueError(f"unrecognized blob {path}: {actual}")
    return data


def prepare(results):
    src = RUN / "theory/joint-row-covers/five-shifts/positive.json"
    subprocess.run(["node", str(HERE / "build.mjs"), str(src), str(results)], check=True)
    for path, sha, module in INPUTS:
        dest = results / (module + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(pinned(RUN / path, sha))


def stage(phase, manifest):
    prefix = [row[2] for row in INPUTS] if phase == "support" else []
    return prefix + manifest["phases"][phase]


def finish(results, runner, version, manifest):
    audit = (results / (manifest["audit"] + ".log")).read_text()
    reports = {}
    for name in manifest["names"]:
        expr = r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = re.findall(expr, audit)
        if len(matches) != 1:
            raise ValueError(f"missing or duplicate axiom report for {name}")
        values = sorted(x.strip() for x in matches[0].split(",") if x.strip())
        if not set(values) <= runner.ALLOWED:
            raise ValueError(f"unexpected axioms for {name}: {values}")
        reports[name] = values
    commands = [json.loads(line) for line in (results / "commands.jsonl").read_text().splitlines()]
    expected = [name for phase in PHASES for name in stage(phase, manifest)]
    if [row["module"] for row in commands] != expected or any(row["exit"] != 0 for row in commands):
        raise ValueError("incomplete kernel compilation trace")
    summary = {"status": "kernel_checked", "scope": "first five Catalan rows on one odd CRT progression",
               "minimum_catalan_index": 6, "base_period": manifest["base_period"],
               "hole_count": manifest["hole_count"], "factor_count": manifest["factor_count"],
               "point_count": manifest["point_count"], "axiom_reports": len(reports),
               "registered_witness_axioms": reports["W39FiveRows.registered_witness_index"],
               "lean_commands": len(commands), "root_established": False, "official_checked": False}
    result = {**manifest, **summary, "toolchain": version, "formal_commit": runner.FORMAL,
              "mathlib_commit": runner.MATHLIB, "statement_git_blob": INPUTS[0][1],
              "commands": commands, "axioms": reports}
    (results / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(summary), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--phase", choices=PHASES, required=True)
    args = parser.parse_args()
    helper = RUN / "two-row/check.py"
    pinned(helper, "6d9c818c5983591ffeb7790962875228b86971d1")
    spec = importlib.util.spec_from_file_location("pinned_lean_runner", helper)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    results = args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    if args.phase == "support":
        prepare(results)
    manifest = json.loads((results / "manifest.json").read_text())
    compiler, version, env = runner.checked_environment(args.formal.resolve(), results)
    for module in stage(args.phase, manifest):
        runner.run_module(module, compiler, env, results, module == manifest["audit"])
    if args.phase == "assemble":
        finish(results, runner, version, manifest)


if __name__ == "__main__":
    main()
