"""Collect independent Lean kernel receipts and keep each successful object."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

build = Path("build").resolve()
out = Path("diagnostics").resolve()
out.mkdir(exist_ok=True)
stock = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in stock and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in stock
source_commit = os.environ["CANDIDATE"]
run_id = os.environ["GITHUB_RUN_ID"]
mode = sys.argv[1]
if mode == "base":
    modules = ["H2Basics", "H2Physics", "H2Right", "H2Ranks", "H2Data", "H2Filters", "H2Visit", "H2Transfer"]
elif mode == "rank":
    rank = int(sys.argv[2])
    assert 9 <= rank <= 14
    modules = [f"H2Domain{rank}", f"H2Traversal{rank}", f"H2Continue{rank}"]
elif mode == "bitplanes":
    modules = ["H2PlaneCaps", "H2OnlyRows", "H2PlaneTruth", "H2PlaneNumbers", "H2PlaneAlgebra",
               "H2LocalProof", "H2LookupProof", "H2NumericNear", "H2NumericFar"]
elif mode == "incremental":
    modules = ["H2Increment", "H2IncrementPilot", "H2IncrementVisit", "H2IncrementRank14"]
elif mode == "join":
    modules = ["H2Join"]
else:
    raise ValueError(mode)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def record(name):
    src = build / (name + ".lean")
    obj = build / (name + ".olean")
    imports = re.findall(r"^import (H2\w+)$", src.read_text(encoding="utf-8"), re.M)
    missing = [dep for dep in imports if not (build / (dep + ".olean")).is_file()]
    cmd = ["lean", "-DwarningAsError=true", "-M6096", "-o", obj.name, src.name]
    result = {"module": name, "compiler": stock, "source_commit": source_commit,
              "workflow_commit": os.environ["GITHUB_SHA"], "run": run_id, "source_sha256": digest(src),
              "command": cmd, "budget_seconds": 1800, "dependencies": imports}
    if missing:
        result.update(status="blocked", missing=missing)
    else:
        launch = time.monotonic()
        log = out / (name + ".log")
        with log.open("wb") as stream:
            try:
                check = subprocess.run(cmd, cwd=build, env=dict(os.environ, LEAN_PATH=str(build)),
                                       stdout=stream, stderr=subprocess.STDOUT, timeout=1800)
                status = "accepted" if check.returncode == 0 else "failed"
                result["exit_status"] = check.returncode
            except subprocess.TimeoutExpired:
                status = "timeout"
        stdout = log.read_text(encoding="utf-8", errors="replace")
        for listing in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", stdout):
            if set(x.strip() for x in listing.split(",") if x.strip()) - {"propext", "Quot.sound", "Classical.choice"}:
                status = "unexpected-axioms"
        if re.search(r"\b(?:error|warning):|sorryAx", stdout):
            status = "failed"
        if status == "accepted" and (not obj.exists() or obj.stat().st_size <= 64):
            status = "missing-object"
        if status == "accepted":
            result["object_sha256"] = digest(obj)
        else:
            for output in build.glob(name + ".olean*"):
                output.unlink()
        result.update(status=status, seconds=round(time.monotonic() - launch, 3), stdout=stdout)
    (out / (name + ".json")).write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(name, result["status"], result.get("seconds"), flush=True)
    if result["status"] not in {"accepted", "blocked"}:
        print(result.get("stdout", "")[-4000:], flush=True)
    return result["status"] == "accepted"

accepted = {name: record(name) for name in modules}
if mode == "base":
    # Rank jobs can still certify their domains when the independent continuation transfer fails.
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as outputs:
        print("rankable=" + str(accepted["H2Data"] or accepted["H2Transfer"]).lower(), file=outputs)
if not all(accepted.values()):
    sys.exit(1)
