"""Recompile W50's pinned 10,099-word corpus with the stock Windows kernel."""
import concurrent.futures
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

workspace = Path(os.environ["GITHUB_WORKSPACE"])
relative_run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
source = workspace / "fleet" / relative_run
stage = workspace / "stage"
stage.mkdir()
os.environ["LEAN_PATH"] = str(stage)
os.environ["PYTHONUTF8"] = "1"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def grade(module):
    command = ["lean", "-j1", "-o", module + ".olean", module + ".lean"]
    result = subprocess.run(command, cwd=stage, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    raw = result.stdout.replace(b"\r\n", b"\n")
    (stage / (module + ".log")).write_bytes(raw)
    print("+ " + " ".join(command), flush=True)
    print(digest(stage / (module + ".lean")) + "  " + module + ".lean", flush=True)
    print(raw.decode("utf-8"), end="", flush=True)
    result.check_returncode()
    subprocess.run([sys.executable, str(source / "checks/audit_lean_log.py"),
                    module + ".lean", module + ".log"], cwd=stage, check=True)


def run_independent(modules):
    # Each invocation uses one kernel thread and a distinct output module.
    workers = min(4, os.cpu_count() or 1)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        for _ in pool.map(grade, modules):
            pass


subprocess.run(["lean", "--version"], check=True)
subprocess.run(["git", "-C", str(workspace / "fleet"), "rev-parse", "HEAD"], check=True)
subprocess.run([sys.executable, str(source / "checks/emit_thirteen_word_bounds.py"),
                str(source / "receipts/thirteen-ten-core-words"), str(stage)], check=True)
for path in stage.iterdir():
    if path.suffix in {".txt", ".lean"}:
        path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n"))
for module in ("ExtensionCensusCore", "ChunkFrequency"):
    shutil.copyfile(source / "finite" / (module + ".lean"), stage / (module + ".lean"))
    grade(module)

blocks = (stage / "blocks.txt").read_text(encoding="utf-8").splitlines()
bands = (stage / "bands.txt").read_text(encoding="utf-8").splitlines()
assert len(set(blocks)) == len(blocks) == 316
assert len(set(bands)) == len(bands) == 20
run_independent(blocks)
run_independent(bands)
grade("WordFrequencyCensus")

log = (stage / "WordFrequencyCensus.log").read_text(encoding="utf-8")
for name in ("count", "verified"):
    assert "'Erdos132.WordFrequency." + name + "'" in log
files = sorted(p for p in stage.iterdir() if p.suffix in {".lean", ".olean", ".log"})
manifest = "".join(digest(p) + "  " + p.name + "\n" for p in files)
(stage / "SHA256SUMS").write_bytes(manifest.encode("ascii"))
print(f"Verified {len(blocks)} blocks, {len(bands)} bands and 10,099 words.", flush=True)
