"""Compile the full finite-graph and discrepancy development with the pinned Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

MODULES = {
    "BinaryFibers": 4, "BinaryGraphCaps": 6, "BinaryScales": 7,
    "BinaryCapacity": 8, "BinaryScaleBarrier": 4, "BinaryIsotropic": 5,
    "BinaryTriple": 4, "BinaryThirdScale": 3, "BinaryTripleException": 3,
    "BinaryTriplePatterns": 4, "BinaryBent": 5, "BinarySwitched": 3,
    "BinarySwitchSharp": 3, "BinarySwitchGram": 7, "BinarySwitchFrequency": 4,
    "BinaryBlueSurplus": 4, "BinaryBlueHistogram": 1,
    "RamseyTripleEnergy": 3, "RamseyPuncturedEnergy": 3, "RamseyExteriorTriple": 3,
    "RamseyDistinctEnergy": 3, "RamseyExteriorPatterns": 4, "RamseySharpExterior": 2,
    "RamseyFlatRows": 2, "RamseyDeletedVertex": 3, "RamseyCubeEnum": 4,
    "RamseySwitchedMatrix": 5,
    "RamseyInducedBias": 4, "BinaryInducedBias": 3,
    "BinaryAntipodal": 7, "BinaryAntipodalCaps": 5, "BinaryAntipodalCliques": 6,
    "BinaryTriangleSwitch": 2, "BinarySwitchUniqueness": 2, "RamseyCliqueEnergy": 2, "BinaryAntipodalEnergy": 3,
    "BinaryBalancedHalf": 3, "BinaryAntipodalFour": 5,
    "RamseyWelch": 3, "RamseyWelchFour": 2, "RamseyWelchCells": 2, "RamseyWelchExterior": 3, "RamseyWelchCentered": 1,
    "BinaryArbitraryClique": 3, "BinaryLabelledClique": 3,
    "RamseyOneSidedEnergy": 3, "RamseyOneSidedBound": 2, "RamseyPositiveFour": 1, "RamseyPositiveScale": 2, "RamseyMonochromeFour": 2,
    "RamseySwitchRigidity": 2, "RamseySwitchGraph": 4, "RamseySwitchPlane": 4, "RamseySwitchCount": 2, "RamseySwitchScale": 3,
    "RamseySwitchKernel": 4,
    "RamseySwitchWitness": 2,
    "RamseySwitchSingle": 3,
    "RamseySwitchIff": 2,
    "RamseySwitchMajority": 2,
    "RamseySwitchCliques": 4,
    "RamseyHadamardSwitch": 3,
    "RamseyHadamardOrbit": 3,
    "RamseyHadamardDefect": 2,
    "RamseyCoherenceEnergy": 1,
    "RamseyCoherenceGap": 2,
    "RamseyCoherenceUnit": 2,
    "RamseyCoherenceFinite": 2,
    "RamseyCoherenceConference": 2,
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
        cmd = [args.lean, "-j1", "-DwarningAsError=true", "--json", "--root=" + str(source), "-o", str(obj), str(path)]
        search_path = os.pathsep.join(filter(None, (str(build), args.core_overlay)))
        run = subprocess.run(cmd, env=dict(os.environ, LEAN_PATH=search_path), stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=300)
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
