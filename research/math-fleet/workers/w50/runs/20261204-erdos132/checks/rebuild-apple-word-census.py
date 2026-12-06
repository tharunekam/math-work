"""Recheck the accepted literal census source natively on Apple before feeding its modules to orbit checking."""
import concurrent.futures
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

workspace = Path(os.environ["GITHUB_WORKSPACE"])
original = workspace / "accepted-word-artifact"
native = workspace / "enumeration"
native.mkdir()
source = workspace / "evidence/research/math-fleet/workers/w50/runs/20261204-erdos132"
audit = source / "checks/audit_lean_log.py"
os.environ["LEAN_PATH"] = str(native)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def grade(module):
    source_path = original / (module + ".lean")
    local = native / source_path.name
    shutil.copyfile(source_path, local)
    command = ["lean", "-j1", "-o", module + ".olean", module + ".lean"]
    result = subprocess.run(command, cwd=native, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = native / (module + ".log")
    log.write_bytes(result.stdout)
    print("+ " + " ".join(command) + "\n" + sha(local) + "  " + local.name + "\n" +
          result.stdout.decode("utf-8", errors="replace") + "exit=" + str(result.returncode), flush=True)
    result.check_returncode()
    subprocess.run([sys.executable, str(audit), str(local), str(log)], check=True)


subprocess.run(["lean", "--version"], check=True)
for line in (original / "SHA256SUMS").read_text(encoding="ascii").splitlines():
    digest, filename = line.split("  ", 1)
    path = original / filename
    if path.parent != original or sha(path) != digest:
        raise ValueError("Input inventory differs at " + filename)
for module in ("ExtensionCensusCore", "ChunkFrequency"):
    grade(module)
blocks = [f"WordFrequency{n:03d}" for n in range(316)]
bands = [f"WordFrequencyBand{n:02d}" for n in range(20)]
with concurrent.futures.ThreadPoolExecutor(max_workers=min(os.cpu_count() or 1, 4)) as pool:
    list(pool.map(grade, blocks))
    list(pool.map(grade, bands))
grade("WordFrequencyCensus")
files = sorted(native.iterdir())
(native / "SHA256SUMS").write_bytes("".join(sha(x) + "  " + x.name + "\n" for x in files).encode("ascii"))
