"""Run the repository's original checker and retain its full result."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

root = Path.cwd()
out = root / "receipt"
base = root / "canonical"
suite = root / "worker" / os.environ["WORK"]
identifier = os.environ["ID"]
target = "proofs/" + identifier + ".lean"
source = (base / target).read_bytes()
expected = json.loads((suite / "manifest.json").read_bytes())

def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

assert len(source) == expected["bytes"] < 512 * 1024
assert sha256(source).hexdigest() == expected["sha256"]
assert blob(source) == expected["git_blob"]
parent = "reductions/" + identifier.rsplit(".", 1)[0] + ".lean"
assert blob((base / parent).read_bytes()) == expected["prerequisite_blob"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version

cmd = ["bash", "tools/check.sh", target, str(out / "verdict.json")]
begin = time.monotonic()
r = subprocess.run(cmd, cwd=base, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
(out / "stdout.txt").write_bytes(r.stdout)
(out / "stderr.txt").write_bytes(r.stderr)
verdict_path = out / "verdict.json"
verdict = json.loads(verdict_path.read_bytes()) if verdict_path.is_file() else None
receipt = {
    "workflow_commit": os.environ["GITHUB_SHA"],
    "source_commit": os.environ["CANDIDATE"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "prerequisite": parent,
    "prerequisite_blob": expected["prerequisite_blob"],
    "base": os.environ["PARENT"],
    "formal": os.environ["FC_REV"],
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "version": version,
    "command": cmd,
    "path": target,
    "bytes": len(source),
    "blob": blob(source),
    "sha256": sha256(source).hexdigest(),
    "exit": r.returncode,
    "stdout": r.stdout.decode("utf-8", "replace"),
    "stderr": r.stderr.decode("utf-8", "replace"),
    "seconds": round(time.monotonic() - begin, 3),
    "verdict": verdict,
}
(out / "checker.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print("W382_DENSE21_GENERATED_STOCK", json.dumps(receipt), flush=True)
assert r.returncode == 0 and verdict and verdict["ok"] and verdict["verdict"] == "accepted"
assert verdict["target"] == expected["target"] and verdict["theorem"] == "OMA.solution"
assert not re.search(r"sorryAx|\bwarning:", verdict["log"])
