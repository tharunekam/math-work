"""Check the changed zero-child recurrence directly from the exact publication bytes."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

workspace = Path(sys.argv[1]).resolve()
source_dir = workspace / "work/research/math-fleet/workers/w406/positive/compact-release/predict-cutoffs/terminal-threshold"
registered, = (source_dir / "proofs").glob("*.lean")
source = registered.read_bytes()
digest = "9d6d13f0be169acddc9a13aa922c1354948053d1cba91ac34c2969b5f57b02f9"
if hashlib.sha256(source).hexdigest() != digest or len(source) != 522144:
    raise ValueError("unexpected registered candidate")
stop = b"/- Reconstruct local integer charges from a cutoff and the factors at a state."
if source.count(stop) != 1:
    raise ValueError("the full compact evaluator boundary has changed")
prefix, _ = source.split(stop)
if not prefix.rstrip().endswith(b"end MathFleet.W114.ZeroThree"):
    raise ValueError("incomplete certificate-chunk soundness prefix")
formal = workspace / "formal"
results = workspace / "results"
theorems = ["derive_of_valid", "checkPolicyWith_sound", "verifyOrderedChunk"]
theorems = ["MathFleet.W114.ZeroThree." + name for name in theorems]
audit = "".join("#print axioms " + name + "\n" for name in theorems).encode()
target = formal / "TerminalThresholdBridge.lean"
target.write_bytes(prefix + audit)
args = ["lake", "env", "lean", target.name]
compiled = subprocess.run(args, cwd=formal, capture_output=True, timeout=1200)
stdout = compiled.stdout.decode("utf-8")
stderr = compiled.stderr.decode("utf-8")
(results / "terminal-bridge.stdout.txt").write_bytes(compiled.stdout)
(results / "terminal-bridge.stderr.txt").write_bytes(compiled.stderr)
receipt = {
    "verification_time":datetime.now(timezone.utc).isoformat(),
    "target":"The complete source prefix through the ordered zero-price chunk soundness theorem",
    "candidate_source_commit":subprocess.check_output(["git","-C",str(workspace / "work"),"rev-parse","HEAD"],text=True).strip(), "candidate_sha256":digest,
    "prefix_sha256":hashlib.sha256(prefix).hexdigest(), "prefix_bytes":len(prefix),
    "actual_file_sha256":hashlib.sha256(target.read_bytes()).hexdigest(),
    "canonical_base":os.environ["BASE"], "formal_conjectures":os.environ["FCPIN"],
    "lean":subprocess.check_output(["lean","--version"], cwd=formal, text=True).strip(),
    "mathlib":subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"], cwd=formal,text=True).strip(),
    "run":os.environ["GITHUB_RUN_ID"], "commands":[{"argv":args,"exit":compiled.returncode,
    "stdout":stdout,"stderr":stderr}], "axioms":{},
}
output = results / "terminal-bridge.json"
def save():
    output.write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
save()
print(stdout,stderr,flush=True)
compiled.check_returncode()
for name in theorems:
    matched = re.search(re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",stdout)
    if matched:
        axioms = [a.strip() for a in matched.group(1).split(",") if a.strip()]
    elif name + "' does not depend on any axioms" in stdout:
        axioms = []
    else:
        raise ValueError("missing axiom report for "+name)
    if set(axioms) - {"propext","Quot.sound","Classical.choice"}:
        raise ValueError("unexpected axiom for "+name)
    receipt["axioms"][name] = axioms
receipt["result"] = "KERNEL_VERIFIED_GENERIC_ZERO_BRIDGE"
save()
