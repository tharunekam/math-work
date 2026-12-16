"""Run the pinned native kernel on the exact checked-in color transport source."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path.cwd()
repo = root / "harness"
formal = root / "formal"
result = root / "result"
result.mkdir(exist_ok=True)
native = Path(os.environ["GRAPH_LEAN_BIN"])
env = dict(os.environ, PATH=str(native) + os.pathsep + os.environ["PATH"])
def run(stem, args, cwd):
    argv = list(map(str, args))
    p = subprocess.run(argv, cwd=cwd, env=env, capture_output=True)
    (result / (stem + ".command")).write_text(subprocess.list2cmdline(argv) + "\n")
    (result / (stem + ".stdout")).write_bytes(p.stdout)
    (result / (stem + ".stderr")).write_bytes(p.stderr)
    (result / (stem + ".exit")).write_text(str(p.returncode) + "\n")
    print((p.stdout + p.stderr).decode("utf-8", "replace"), flush=True)
    p.check_returncode()
    return p.stdout

head = run("worker", ["git", "rev-parse", "HEAD"], repo).decode().strip()
version = run("kernel", [native / "lean.exe", "--version"], formal).decode()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert run("formal", ["git","rev-parse","HEAD"], formal).decode().strip() == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert run("mathlib", ["git","rev-parse","HEAD"], formal/".lake/packages/mathlib").decode().strip() == "0df444a360eaa60ab8c11dca51a86af692955474"
src = subprocess.check_output(["git", "show", "HEAD:research/math-fleet/workers/w9061618/research/E19PairBudget.lean"], cwd=repo)
assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b", src)
file = formal / "E19PairBudget.lean"
file.write_bytes(src)
out = run("theorems", [native / "lake.exe","env",native / "lean.exe","-DwarningAsError=true","-DElab.async=false","--json",file.name], formal)
audits = [json.loads(line)["data"] for line in out.splitlines() if line.strip()]
for t in ("total_pairs","savings","budget_23","six_size_sum","profile","eleven_all_triples"):
    only = [s for s in audits if "'E19PairBudget."+t+"'" in s]
    assert len(only)==1, (t,only)
    ax = re.search(r"depends on axioms: \[(.*?)\]",only[0])
    assert "does not depend on any axioms" in only[0] or (ax and set(ax[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"})
(result/"receipt.json").write_text(json.dumps({"commit":head,"source_sha256":hashlib.sha256(src).hexdigest(),"version":version,"audits":audits},indent=2))
