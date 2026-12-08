"""Replay the 59 support maps and their original real-weight transfer in the pinned Lean environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path.cwd()
FORMAL = ROOT / "formal"
EVIDENCE = ROOT / "evidence"
BASE = "research/math-fleet/workers/w160/verification/bounded-subtrees"
CONTROL = Path(__file__).resolve().parent
MODULES = ROOT / "proof"
RESULT = ROOT / "result"
HASH = lambda b: hashlib.sha256(b).hexdigest()
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main():
    MODULES.mkdir()
    RESULT.mkdir(exist_ok=True)
    request = json.loads((EVIDENCE / BASE / "request.json").read_bytes())
    runtime = json.loads((ROOT / "support/runtime.json").read_bytes())["vars"]
    env = {**os.environ, **runtime, "LEAN_PATH": str(MODULES) + os.pathsep + runtime["LEAN_PATH"]}
    version = subprocess.check_output(["lean", "--version"], cwd=FORMAL, env=env, text=True).strip()
    assert request["lean_commit"] in version
    inputs = {**request["core"], **request["auxiliary"]["sources"]}
    names = ["Interpolation", "TenPacket", "TenMeaning", "W160Mask", "SupportLift", "TenSupportHom", "TenSupportTable"]
    records = {}
    for name in names:
        pin = inputs[name]
        src = (EVIDENCE / pin["path"]).read_bytes()
        assert HASH(src) == pin["sha256"] and len(src) == pin["bytes"]
        if name == "TenSupportTable":
            corrected = (CONTROL / "TenSupportTable.lean").read_bytes()
            assert src.count(b"(((images[k.val]!") == 1
            assert src.replace(b"(((images[k.val]!", b"((images[k.val]!") == corrected
            src = corrected
        (MODULES / (name + ".lean")).write_bytes(src)

    statements = request["auxiliary"]["targets"]
    audit = "import TenSupportTable\n" + "".join("#check " + t + "\n#print axioms " + t + "\n" for t in statements)
    (MODULES / "FreshSupport.lean").write_text(audit)
    for name in names + ["FreshSupport"]:
        src = MODULES / (name + ".lean")
        obj = MODULES / (name + ".olean")
        cmd = ["lean", "-j1", "--root=" + str(MODULES), "-o", str(obj), str(src)]
        job = subprocess.run(cmd, cwd=FORMAL, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=2400)
        (RESULT / (name + ".log")).write_bytes(job.stdout)
        records[name] = dict(command=cmd, exit=job.returncode, source_sha256=HASH(src.read_bytes()), stdout_sha256=HASH(job.stdout))
        print(name, job.returncode, job.stdout.decode(errors="replace"), flush=True)
        job.check_returncode()
        assert b"sorryAx" not in job.stdout and b"declaration uses 'sorry'" not in job.stdout
        records[name]["olean_sha256"] = HASH(obj.read_bytes())
    raw = (RESULT / "FreshSupport.log").read_text()
    receipts = {}
    for target in statements:
        match = re.search(re.escape("'" + target + "' depends on axioms:") + r"\s*\[([^\]]+)\]", raw)
        assert match, target
        axioms = {v.strip() for v in match[1].split(",")}
        assert axioms <= ALLOWED, axioms
        receipts[target] = sorted(axioms)
    receipt = dict(commit=os.environ["GITHUB_SHA"], formal=request["formal"], mathlib=request["mathlib"],
                   compiler=version, finite_maps=59, ordered_pairs=15104, declarations=receipts, modules=records)
    (RESULT / "support-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")


if __name__ == "__main__":
    main()
