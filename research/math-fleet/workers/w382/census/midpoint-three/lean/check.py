"""Compile the 33-site rank-18 catalogue and all physical three-site midpoint cases with the pinned Lean kernel and audit each public conclusion."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import threading

root = Path(__file__).resolve().parent
receipt = root / "receipt"
receipt.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(root))
lean = os.environ.get("W382_LEAN", "lean")
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "version 4.33.1" not in version:
    raise RuntimeError(version)
print(version, flush=True)
permitted = {"propext", "Classical.choice", "Quot.sound"}
report = {}
lock = threading.Lock()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def compile_module(src):
    name = src.stem
    obj = src.with_suffix(".olean")
    cmd = [lean, "-j1", "-DwarningAsError=true", "-s", "262144", "-o", obj.name, src.name]
    proc = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = receipt / (name + ".log")
    log.write_bytes(proc.stdout)
    stdout = proc.stdout.decode("utf-8", errors="strict")
    for token in ["sorryAx", "declaration uses 'sorry'", "failed to synthesize", "error:"]:
        if token in stdout:
            raise RuntimeError(name + ": " + stdout[:8000])
    if proc.returncode:
        raise RuntimeError(f"{name} exited {proc.returncode}: {stdout[:8000]}")
    declared = re.findall(r"^#print axioms (\w+)$", src.read_text(), re.M)
    found = {}
    for line in stdout.splitlines():
        match = re.search(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if match:
            axioms = sorted(a.strip() for a in (match[2] or "").split(",") if a.strip())
            if set(axioms) - permitted:
                raise RuntimeError(f"{name}: {match[1]} uses {axioms}")
            found[match[1].rsplit(".", 1)[-1]] = axioms
    if set(found) != set(declared):
        raise RuntimeError(f"{name}: expected {declared}, observed {found}: {stdout[:1200]}")
    row = {"command": cmd, "exit_status": proc.returncode, "stdout_sha256": digest(log),
           "source_sha256": digest(src), "olean_sha256": digest(obj), "axioms": found}
    with lock:
        report[name] = row
        print(name + " kernel exit 0", flush=True)

def run():
    base = root.parents[1] / "sparse-midpoint" / "Sparse33Logic.lean"
    shutil.copyfile(base, root / base.name)
    compile_module(root / "Sparse33Logic.lean")
    compile_module(root / "SparseEighteenBase.lean")
    parts = sorted([*root.glob("SuffixRank18Part*.lean"), *root.glob("SuffixExtensions*.lean"),
                    *root.glob("MidpointOpposites*.lean"), root / "SparseHalfRankLimit.lean", root / "SharpThreeExamples.lean"],
                   key=lambda p: p.stat().st_size, reverse=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("W382_JOBS", "3"))) as pool:
        list(pool.map(compile_module, parts))
    for name in ["SuffixRank18", "AllSuffixExtensions", "AllMidpointOpposites", "ThreeMidpointSites"]:
        compile_module(root / (name + ".lean"))
    if len(report) != len(list(root.glob("*.lean"))):
        raise RuntimeError("uncompiled Lean input")
    print("verified sparse_three and all 1,070 suffix and 1,303 physical opposite cases", flush=True)

try:
    run()
finally:
    (receipt / "index.json").write_text(json.dumps({"version": version,
        "commit": os.environ.get("GITHUB_SHA"), "results": report}, indent=2, sort_keys=True) + "\n")
