"""Check external Hamming balls in graph clique avoiders on the pinned native Lean toolchain."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

MODULES = {
    "Support": 4,
    "ErdosFirstMomentExternal": 0,
    "ErdosCellFirstMoment": 3,
    "RamseyGridBinomial": 3,
    "RamseyRowUnitDirections": 3,
    "RamseyConferenceTwoSquares": 4,
    "RamseyRationalFrames": 5,
    "RamseyFourSquareCancel": 4,
    "RamseyGraphVC": 4,
    "RamseyRowTraceEntropy": 3,
    "RamseyRowCollisionRate": 2,
    "RamseyRowCollisionSlack": 3,
    "RamseyRowGramBudget": 3,
    "RamseyRowCollisionCount": 2,
    "RamseyRowBallArithmetic": 3,
    "RamseyRowBallCounting": 5,
    "RamseyRowBallNative": 2,
    "RamseyRowBallAmbient": 3,
    "RamseyRowBallPacking": 4,
    "RamseyRowBallCritical": 2,
    "RamseyRowBallSharp": 4,
    "RamseyRowBallDegree": 4,
    "RamseyRowBallScale": 4,
    "RamseyRowBallEveryLevel": 2,
    "RamseyRowBallMinority": 6,
    "RamseyRowBallLongRadius": 2,
    "RamseyRowBallEquality": 5,
    "RamseyRowBallBalanced": 1,
    "RamseyRowBallCriticalStrict": 3,
    "RamseyRowBallMarked": 3,
    "RamseyRowBallGreedy": 3,
    "RamseyRowBallCriticalLoss": 5,
    "RamseyRowBallCoverSharp": 3,
    "RamseyRowBallDiversity": 4,
    "RamseyRowBallConference": 4,
    "ConferenceBound": 4,
    "ConferenceEquality": 2,
    "ConferenceSaturation": 5,
    "RamseyRowGramGraph": 5,
    "RamseyConferenceBorder": 5,
    "RamseyConferenceOrder": 4,
    "RamseyRowGramEnergy": 2,
    "RamseyRowGramMoments": 2,
    "RamseyRowBallConferenceNative": 3,
    "RamseyRowBallSample": 3,
    "RamseyRowBallShatter": 3,
    "RamseyRowBallConferenceGap": 2,
    "RamseyRowBallShatteredPins": 4,
    "RamseyRowBallShatteredDisjoint": 2,
    "RamseyRowOneDeletion": 1,
    "RamseyRowConferenceVC": 2,
    "RamseyRowCollisionNative": 3,
    "RamseyRowBallNearConference": 1,
    "RamseyRowBallGramVC": 4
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
        module_path = Path(*name.split("."))
        path = (source / module_path).with_suffix(".lean")
        data = path.read_bytes()
        module = data.decode()
        imports = re.findall(r"^(?:public )?import ([A-Za-z0-9_.]+)\s*$", module, re.M)
        dependencies = [dep for dep in imports if dep in MODULES]
        missing = [dep for dep in dependencies if dep not in records]
        if missing:
            raise ValueError(f"{name} has missing or unordered dependencies {missing}")
        blocked = [dep for dep in dependencies if not records[dep]["accepted"]]
        if blocked:
            records[name] = {"accepted": False, "blocked": blocked, "axioms": {}, "source_sha256": digest(data)}
            print(name, "BLOCKED", blocked, flush=True)
            continue
        declarations = re.findall(r"^#print axioms (\S+)\s*$", module, re.M)
        if len(set(declarations)) != expected or len(declarations) != expected:
            raise ValueError(f"{name}: incorrect number of declarations")
        obj = (build / module_path).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = [args.lean, "-j1", "-DwarningAsError=true", "--json", "--root=" + str(source), "-o", str(obj), str(path)]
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
    receipt = {"source_commit": args.commit, "lean_version": version, "modules": records}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if not all(item["accepted"] for item in records.values()):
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
