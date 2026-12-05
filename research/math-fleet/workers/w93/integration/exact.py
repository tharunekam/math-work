"""Connect the independently checked, sharded refutation to the registered H3 theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPLAY_SHA = "98f73927c44cff284ade4678c2cdcf91ce1ebd5b"
ROOT = Path.cwd()
FORMAL = ROOT / "formal"
RESULT = ROOT / "result"
WORK = ROOT / "work"
WORKER = ROOT / "evidence/research/math-fleet/workers/w93"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def run(args, directory, name, env=None):
    log = RESULT / (name + ".log")
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=directory, stdout=stream,
                                stderr=subprocess.STDOUT, env=env, timeout=1250)
    if result.returncode:
        msg = log.read_text(errors="replace")[-3500:]
        print(msg, flush=True)
        print("::error::" + msg.replace("%", "%25").replace("\n", "%0A").replace("\r", "%0D"), flush=True)
        raise SystemExit(result.returncode)
    return log.read_text(errors="replace")

def main():
    RESULT.mkdir(exist_ok=True)
    manifest = json.loads((WORK / "manifest.json").read_text())
    if manifest["source_commit"] != REPLAY_SHA:
        raise ValueError("unexpected source commit in the independent replay")
    run([sys.executable, str(WORKER / "replay/verify.py"), "finish", str(WORK), str(ROOT / "products")],
        ROOT, "independent-geometry")
    shutil.copyfile(WORK / "receipts/complete-geometry.json", RESULT / "complete-geometry.json")
    problem = json.loads((WORKER / "STATE.json").read_text())["problem_id"]
    parent = "OMAReductions.R_" + problem.rsplit(".", 1)[0].replace(".", "_")
    library = FORMAL / "OMAReductions"
    library.mkdir(exist_ok=True)
    for path in sorted((ROOT / "canonical/reductions").glob("*.lean")):
        module = "R_" + re.sub(r"[^A-Za-z0-9]", "_", path.stem) + ".lean"
        shutil.copyfile(path, library / module)
    with (FORMAL / "lakefile.toml").open("a") as settings:
        settings.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n')
        settings.write("leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n")
    run(["lake", "build", parent], FORMAL, "canonical-ancestry")
    proof_file = WORKER / "proofs" / (problem + ".lean")
    candidate = proof_file.read_text()
    final = candidate[candidate.index("theorem OMA.solution : "):]
    bridge = (WORKER / "bridge/SemanticToH3.lean").read_text()
    target = parent.removeprefix("OMAReductions.") + ".H3"
    if not final.startswith("theorem OMA.solution : OMA." + target + " := by"):
        raise ValueError("target of candidate and original registry disagree")
    source = "import " + parent + "\nimport Mathlib\nimport W93Certified\n" + bridge + "\n" + final
    source += "\n#print axioms OMA.solution\n"
    submitted = FORMAL / "W93Exact.lean"
    submitted.write_text(source)
    shutil.copyfile(submitted, RESULT / submitted.name)
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    env = {**os.environ, "LEAN_PATH": str(WORK) + os.pathsep + search}
    log = run(["lean", "-j1", "-o", "W93Exact.olean", "W93Exact.lean"], FORMAL, "exact-h3", env)
    match = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
    if not match or not {a.strip() for a in match.group(1).split(",")} <= ALLOWED_AXIOMS:
        raise RuntimeError("failed axiom audit: " + log[-2000:])
    receipt = {
        "theorem": "OMA." + target, "public_name": "OMA.solution",
        "replay_run": 47488622142, "kernel_commit": REPLAY_SHA, "evidence_commit": os.environ["GITHUB_SHA"],
        "canonical_commit": os.environ["CANONICAL"], "formal_commit": os.environ["FORMAL"],
        "bridge_sha256": hashlib.sha256(bridge.encode()).hexdigest(),
        "exact_module_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "axiom_report": match.group(0), "geometric_inputs": manifest["input_count"],
        "learned_clauses": manifest["learned_count"],
    }
    (RESULT / "exact-h3.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    main()
