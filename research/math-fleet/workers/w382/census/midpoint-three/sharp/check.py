"""Compile the physical classifications of every 40-point extremizer in the sparse midpoint family."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import threading

source = Path(__file__).resolve().parent
root = Path(os.environ["RUNNER_TEMP"]) / "sharp-case-modules"
root.mkdir(exist_ok=True)
receipt = source / "receipt"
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
    base = source.parent / "lean"
    for path in [source.parents[1] / "sparse-midpoint" / "Sparse33Logic.lean",
                 base / "SparseEighteenBase.lean", base / "SharpThreeExamples.lean",
                 *source.glob("*.lean")]:
        shutil.copyfile(path, root / path.name)
    for name in ["Sparse33Logic","SparseEighteenBase","SharpThreeExamples","SharpOppositeBase","SharpMaximal"]:
        compile_module(root / (name+".lean"))
    parts = sorted(root.glob("SharpOpposites*.lean"), key=lambda p:p.stat().st_size, reverse=True)
    if len(parts) != 55:
        raise RuntimeError("incomplete physical catalogue")
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(compile_module,parts))
    compile_module(root/"AllSharpOpposites.lean")
    print("All 1,303 physical half supports imply containment of one of the four sharp boards.",flush=True)
    # Retain a separate ordinary kernel receipt before rebuilding the global root catalogue.
    save()
    names = ["SuffixRank18","AllSuffixExtensions","SparseHalfRankLimit"]
    origins = [*base.glob("SuffixRank18Part*.lean"), *base.glob("SuffixExtensions*.lean")]
    for path in origins+[base/(n+".lean") for n in names]:
        shutil.copyfile(path,root/path.name)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(compile_module, sorted((root/p.name for p in origins),key=lambda p:p.stat().st_size,reverse=True)))
    for name in [*names,"FourSharpMidpointBoards"]:
        compile_module(root/(name+".lean"))
    print("All 40-point extrema in the stated family are exactly the four explicitly verified boards.",flush=True)

def save():
    (receipt/"index.json").write_text(json.dumps({"version":version,
        "commit":os.environ.get("GITHUB_SHA"),"results":report},indent=2,sort_keys=True)+"\n")

try:
    run()
finally:
    save()
