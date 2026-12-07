import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

evidence = Path(os.environ["GITHUB_WORKSPACE"]) / "evidence" / "research/math-fleet/workers/w50/runs/20261204-erdos132"
env = os.environ.copy()
env["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + env.get("LEAN_PATH", "")
files = [("PlanarGram", evidence / "finite/PlanarGram.lean")]
for name in ("CircleMomentAlgebra", "CircleMomentBalance", "CircleMomentIntrinsic", "CircleMomentRows", "CircleMomentCounts", "CircleMomentRarity", "CircleMomentSharp"):
    files.append((name, evidence / "one-circle-moments" / (name + ".lean")))
failed = set()
for name, source in files:
    target = Path(name + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    src = target.read_bytes()
    imports = {ln.split()[1] for ln in src.decode().splitlines() if ln.startswith("import ")}
    if deps := imports & failed:
        print("BLOCKED", name, sorted(deps), flush=True)
        failed.add(name)
        continue
    print("SOURCE", name, hashlib.sha256(src).hexdigest(), flush=True)
    cmd = ["lean.exe", "-j1", "-o", name + ".olean", name + ".lean"]
    print("COMMAND", *cmd, flush=True)
    proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(proc.stdout)
    sys.stdout.flush()
    print("EXIT", name, proc.returncode, flush=True)
    if proc.returncode or b"sorryAx" in proc.stdout:
        failed.add(name)
print("FAILED_OR_BLOCKED", sorted(failed), flush=True)
sys.exit(bool(failed))
