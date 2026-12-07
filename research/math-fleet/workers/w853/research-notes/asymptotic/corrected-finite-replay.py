"""Run a pinned W853 finite-order numerical verifier and retain its complete output."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
work = root / "evidence"
old = root / "prerequisite"
relative = Path("research/math-fleet/workers/w853/research-notes/asymptotic")
case = sys.argv[1]
cases = {
    "51": ("finite-energy-51-corrected", ["python3", "verify-order51.py", "--full-inputs"]),
    "52": ("finite-energy-52-corrected", ["node", "run-cold.js"]),
    "58-60": ("finite-energy-58-60-corrected", ["node", "run-cold.js"]),
}
directory, command = cases[case]
source = work / relative / directory
result = root / "results"
result.mkdir(exist_ok=True)
def capture(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()
def checksum(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()
env = dict(os.environ)
if case != "51":
    env["W853_ASYMPTOTIC_BASE"] = str(old / relative)
receipt = {
    "case": case,
    "scope": "Finite-order computer-assisted arithmetic replay",
    "command": command,
    "worker_commit": capture("git", "rev-parse", "HEAD", cwd=work),
    "packet_tree": capture("git", "rev-parse", "HEAD:" + str(relative / directory), cwd=work),
    "prerequisite_commit": capture("git", "rev-parse", "HEAD", cwd=old) if case != "51" else None,
    "python": platform.python_version(),
    "node": capture("node", "--version"),
    "original_root_verdict": None,
}
stdout = result / "stdout.log"
stderr = result / "stderr.log"
start = time.monotonic()
with stdout.open("wb") as out, stderr.open("wb") as err:
    proc = subprocess.run(command, cwd=source, env=env, stdout=out, stderr=err, check=False)
receipt.update(exit_code=proc.returncode, elapsed_seconds=round(time.monotonic()-start, 3),
               stdout_sha256=checksum(stdout), stderr_sha256=checksum(stderr),
               stdout_bytes=stdout.stat().st_size, stderr_bytes=stderr.stat().st_size)
(result / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
if proc.returncode:
    print(stderr.read_text(errors="replace")[-12000:], file=sys.stderr)
raise SystemExit(proc.returncode)
