"""Run the unchanged registered checker and bind its actual outputs to source bytes."""

from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import sys
import time

repo = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
target = "Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2"
proof = "proofs/" + target + ".lean"

def git(*args):
    return subprocess.check_output(["git", *args], cwd=repo, text=True).strip()

def digest(path):
    b = path.read_bytes()
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}

command = ["bash", "tools/check.sh", proof, str(out / "verdict.json")]
manifest = {
    "session": "sess-20261211-2011-da78",
    "started_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "command": command,
    "cwd": str(repo),
    "tested_commit": git("rev-parse", "HEAD"),
    "tested_tree": git("rev-parse", "HEAD^{tree}"),
    "canonical_base": git("rev-parse", "HEAD^1"),
    "diff": git("diff", "--name-status", "HEAD^1", "HEAD"),
    "proof": {"path": proof, "blob": git("rev-parse", "HEAD:" + proof), **digest(repo / proof)},
    "lean_version": subprocess.check_output(["lean", "--version"], text=True).strip(),
    "formal_conjectures": subprocess.check_output(["git", "-C", os.environ["OMA_FC"], "rev-parse", "HEAD"], text=True).strip(),
    "environment": {k: os.environ.get(k) for k in ["OMA_FC", "OMA_CHECK_GIT_SOURCE"]},
    "inputs": {},
}
paths = ["data/catalog.json", "tools/check.sh", "tools/lint.py", "tools/proof_checkout.py", "tools/oma_guard.lean", "tools/oma_stage.lean", "tools/oma_audit.lean"]
paths += subprocess.check_output(["python", "tools/proof_checkout.py", "--prerequisites", proof], cwd=repo, text=True).splitlines()
for path in paths:
    p = repo / path
    if p.is_file():
        manifest["inputs"][path] = {"blob": git("rev-parse", "HEAD:" + path), **digest(p)}
assert manifest["proof"]["sha256"] == "943518e9a73981b5ec961fce770d110e1ed8ce48b0a73bd36821ca7c0d7b25b2"
assert manifest["diff"] == "A\t" + proof
(out / "inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"started": manifest["started_at"], "commit": manifest["tested_commit"], "command": command}), flush=True)
start = time.monotonic()
with (out / "stdout.log").open("wb") as stdout, (out / "stderr.log").open("wb") as stderr:
    result = subprocess.run(command, cwd=repo, stdout=stdout, stderr=stderr)
receipt = {"session": manifest["session"], "finished_at": datetime.datetime.now(datetime.timezone.utc).isoformat(), "exit_code": result.returncode, "seconds": round(time.monotonic() - start, 3), "tested_commit": manifest["tested_commit"], "tested_tree": manifest["tested_tree"], "proof_sha256": manifest["proof"]["sha256"], "outputs": {p.name: digest(p) for p in out.iterdir() if p.is_file()}}
if (out / "verdict.json").exists():
    verdict = json.loads((out / "verdict.json").read_text())
    receipt["verdict"] = verdict.get("verdict")
    receipt["target"] = verdict.get("target")
(out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)
raise SystemExit(result.returncode)
