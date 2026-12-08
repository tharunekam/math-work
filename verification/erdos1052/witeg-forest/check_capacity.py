"""Replay the search-capacity proof with the stock Lean distribution."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

DECLARATIONS = {
    "WitegCapacityForm": ["WitegForest.capacity_eq_proved_floors"],
    "WitegFractionRat": [f"WitegForest.Fraction.{s}" for s in
                         ["value_eq_mkRat", "value_mul", "value_lt", "value_product"]],
    "WitegCapacityValue": ["WitegForest.capacity_value"],
    "WitegCapacityBound": ["WitegForest.pending_le_capacity"],
    "WitegTerminalProduct": ["WitegForest.terminalCap_value"],
    "WitegBudgetArithmetic": [f"WitegForest.Fraction.{s}" for s in ["value_add", "value_sub", "inverse_fold"]],
    "WitegConfigBudget": ["WitegForest.ConfigBudget.valid_iff", "WitegForest.ConfigBudget.corrected_budget"],
    "WitegBaseValue": ["WitegForest.factor_value", "WitegForest.target_value", "WitegForest.base_value"],
    "WitegTailFraction": ["WitegForest.Fraction.tailMultiplier_value"],
}
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
IMPORT = re.compile(r"^(?:public\s+)?import\s+([A-Za-z][\w.]*)\s*$", re.M)
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    source, build = args.source.resolve(), args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    done, visiting, inputs = set(), set(), {}

    def visit(name):
        if name in done:
            return
        if name in visiting:
            raise RuntimeError(f"cyclic dependency at {name}")
        visiting.add(name)
        path = source / (name + ".lean")
        data = path.read_bytes()
        for child in IMPORT.findall(data.decode()):
            if child.startswith("Init.") or child == "Init":
                continue
            visit(child)
        inputs[name] = hashlib.sha256(data).hexdigest()
        visiting.remove(name)
        done.add(name)

    for name in DECLARATIONS:
        visit(name)
    if args.list:
        print(json.dumps(inputs, indent=2))
        return
    env = {**os.environ, "LEAN_PATH": str(build) + os.pathsep + os.environ.get("LEAN_PATH", ""),
           "LEAN_NUM_THREADS": "1"}
    report = {"inputs": inputs, "commands": [], "complete": False}
    receipt = build / "capacity-replay.json"

    def run(argv):
        job = subprocess.run(argv, cwd=build, env=env, capture_output=True, text=True)
        report["commands"].append(dict(argv=argv, exit_code=job.returncode,
                                       stdout=job.stdout, stderr=job.stderr))
        receipt.write_text(json.dumps(report, indent=2) + "\n")
        if job.returncode:
            sys.stderr.write(job.stdout + job.stderr)
            raise SystemExit(job.returncode)
        return job.stdout

    version = run(["lean", "--version"])
    if "4.33.1" not in version or COMPILER not in version:
        raise RuntimeError(f"unexpected Lean: {version.strip()}")
    for name in inputs:
        leaf = name + ".lean"
        shutil.copyfile(source / leaf, build / leaf)
        print(f"Compiling {name}", flush=True)
        run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", name + ".olean", leaf])
    for name, declarations in DECLARATIONS.items():
        probe = name + "Replay.lean"
        code = "import " + name + "\n" + "".join("#print axioms " + n + "\n" for n in declarations)
        (build / probe).write_text(code)
        result = run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", probe])
        parsed = {n: {v.strip() for v in values.split(",") if v.strip()}
                  for n, values in AUDIT.findall(result)}
        if set(parsed) != set(declarations) or any(v - ALLOWED for v in parsed.values()):
            raise RuntimeError(f"axiom audit failed for {name}: {parsed}")
        run(["leanchecker", "-v", name])
    report["complete"] = True
    receipt.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
