"""Compile the full finite-graph and discrepancy development with the pinned Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

MODULES = {
    "BinaryFibers": 4,
    "RamseyCriticalRows": 3,
    "RamseyOppositeClique": 2,
    "BinaryGraphCaps": 6,
    "BinaryBent": 5,
    "BinaryTripleException": 3,
    "RamseySwitchRigidity": 2,
    "RamseyLocalWalsh": 4,
    "RamseyCliqueLocal": 2,
    "RamseyConditionalCovariance": 2,
    "RamseyChildCovariance": 3,
    "RamseyConditionalTest": 2,
    "RamseyCubeWalk": 2,
    "RamseyTripleEnergy": 3,
    "RamseyCycleGap": 1,
    "RamseySwitchGraph": 4,
    "RamseySwitchKernel": 4,
    "RamseyCubeFamily": 1,
    "RamseyCriticalDensity": 4,
    "RamseyHarris": 1,
    "RamseyTwoClosures": 1,
    "RamseyAnchorCylinder": 4,
    "RamseySlicedDensity": 3,
    "RamseyPairCylinder": 1,
    "RamseyCliqueIndependence": 1,
    "RamseyPropertyBCensus": 3,
    "RamseyCliqueFamily": 3,
    "RamseyActualConditional": 3,
    "RamseyPinnedCliques": 1,
    "RamseyPinnedOpposites": 4,
    "RamseyPinnedFamily": 1,
    "RamseyTwoPinBound": 2,
    "RamseyPinnedCodegrees": 4,
    "RamseyCliqueCovariance": 2,
    "RamseyMatchingCensus": 3,
    "RamseyFreeCliqueCovariance": 4,
    "RamseyLowPinBarrier": 2,
    "RamseyMaskCensus": 8,
    "RamseySpliceTools": 3,
    "RamseyBalancedSplit": 4,
    "RamseyOppositeClones": 5,
    "RamseyGeometricPinBarrier": 2,
    "RamseyCloneWeights": 3,
    "RamseyCloneCapacity": 4,
    "RamseyCloneIncidence": 3,
    "RamseyCloneCyclic": 2,
    "RamseyCloneGrowth": 3,
    "RamseyTwinTree": 4,
    "RamseyTwinRefine": 4,
    "RamseyTwinForest": 4,
    "RamseyTwinBudget": 2,
    "RamseyTwinFive": 4,
    "RamseyWidthMoment": 2,
    "RamseyWidthPieces": 4,
    "RamseyWidthGraph": 2
}
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
def digest(data):
    return hashlib.sha256(data).hexdigest()

def check(args):
    source = args.source.resolve()
    out = args.output.resolve()
    build = out / "olean"
    logs = out / "logs"
    build.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6," not in version:
        raise ValueError(version)
    records = {}
    for name, expected in MODULES.items():
        path = source / (name + ".lean")
        data = path.read_bytes()
        module = data.decode()
        dependencies = re.findall(r"^import (\w+)\s*$", module, re.M)
        for dep in dependencies:
            if dep not in records or not records[dep]["accepted"]:
                raise ValueError(f"{name} imported unverified {dep}")
        declarations = re.findall(r"^#print axioms (\S+)\s*$", module, re.M)
        if len(set(declarations)) != expected or len(declarations) != expected:
            raise ValueError(f"{name}: incorrect number of declarations")
        obj = build / (name + ".olean")
        cmd = [args.lean, "-j1", "-M", "400", "-DwarningAsError=true", "--json", "--root=" + str(source), "-o", str(obj), str(path)]
        search_path = os.pathsep.join(filter(None, (str(build), args.core_overlay)))
        run = subprocess.run(cmd, env=dict(os.environ, LEAN_PATH=search_path), stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=720)
        raw = run.stdout
        (logs / (name + ".log")).write_bytes(raw)
        messages = [json.loads(line) for line in raw.splitlines() if line.startswith(b"{")]
        diagnostics = [m["data"] for m in messages if m.get("severity") in {"error", "warning"}]
        axioms = {}
        for msg in messages:
            line = msg.get("data", "")
            printed = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line, re.S)
            empty = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if printed:
                axioms[printed[1]] = [a.strip() for a in printed[2].split(",")]
            elif empty:
                axioms[empty[1]] = []
        accepted = (run.returncode == 0 and obj.is_file() and not diagnostics
                    and set(declarations) == set(axioms)
                    and all(set(v) <= ALLOWED for v in axioms.values()))
        records[name] = {"accepted": accepted, "exit_code": run.returncode, "command": cmd,
                         "source_sha256": digest(data), "log_sha256": digest(raw),
                         "olean_sha256": digest(obj.read_bytes()) if obj.exists() else None,
                         "diagnostics": diagnostics, "axioms": axioms}
        receipt = {"source_commit": args.commit, "lean_version": version, "modules": records}
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(name, len(axioms), accepted, diagnostics, flush=True)
        if not accepted:
            raise SystemExit(1)
    print(f"{len(records)} modules, {sum(len(r['axioms']) for r in records.values())} verified axiom audits")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--core-overlay", default="")
    check(parser.parse_args())
