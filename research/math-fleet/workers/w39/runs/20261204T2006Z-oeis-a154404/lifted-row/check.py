"""Compile the reusable grouped-lift lemmas and one archived two-lift hole."""

import argparse
import hashlib
import importlib.util
import json
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAMES = ["LiftedRowCover.fiber_period", "LiftedRowCover.reject_point",
         "LiftedRowCover.reject_hole", "W39Lift232.rejects_cell"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    helper = HERE.parent / "two-row/check.py"
    raw = helper.read_bytes()
    digest = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if digest != "6d9c818c5983591ffeb7790962875228b86971d1":
        raise ValueError("unrecognized compiler pin and logging helper")
    spec = importlib.util.spec_from_file_location("pinned_lean_runner", helper)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    results = args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    compiler, version, env = runner.checked_environment(args.formal.resolve(), results)
    shutil.copyfile(HERE / "LiftedRowCover.lean", results / "LiftedRowCover.lean")
    source = HERE.parent / "theory/joint-row-covers/five-shifts/positive.json"
    subprocess.run(["node", str(HERE / "make_example.mjs"), str(source), str(results / "ActualLift.lean")],
                   check=True)
    audit = "import ActualLift\n\n" + "\n".join("#print axioms " + name for name in NAMES) + "\n"
    (results / "AuditLift.lean").write_text(audit)
    for name in ("LiftedRowCover", "ActualLift", "AuditLift"):
        runner.run_module(name, compiler, env, results, name == "AuditLift")
    log = (results / "AuditLift.log").read_text()
    axioms = {}
    for name in NAMES:
        pattern = r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = re.findall(pattern, log)
        if len(matches) != 1:
            raise ValueError(f"missing or duplicate axiom report for {name}")
        values = sorted(x.strip() for x in matches[0].split(",") if x.strip())
        if not set(values) <= runner.ALLOWED:
            raise ValueError(f"unexpected axioms for {name}: {values}")
        axioms[name] = values
    commands = [json.loads(line) for line in (results / "commands.jsonl").read_text().splitlines()]
    result = {"status": "kernel_checked", "scope": "modular Fibonacci period, grouped lift, one archived hole",
              "base_period": 10080, "index_mod_base": 232, "shift": 5, "lift": 2,
              "point_divisors": [2207, 23725145626561], "holes_checked": 1,
              "full_five_row_cover_established": False, "root_established": False,
              "certificate_git_blob": "ac3463951466c1d54d126f43e55c176d021fe7bd",
              "formal_commit": runner.FORMAL, "mathlib_commit": runner.MATHLIB,
              "toolchain": version, "commands": commands, "axioms": axioms}
    (results / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
