"""Check the finite-43 trace identities independently on Lean 4.33.1."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

WORK = Path(os.environ["GITHUB_WORKSPACE"])
RESULT = WORK / "results"
STAGE = RESULT / "src"
SOURCE = WORK / "work/research/math-fleet/workers/w406/positive/forced-forest/optimal-width/support"
EXPECTED = {
    "TraceRatio": "8786b83ffe76dd202a31ebf8540947aecdfed156d74b3775e30d42ee87cb6455",
    "RegisteredTrace": "fe01cac5706910a1448900f94eb95e35349de9c6fa5ce11676bb3973703d23fc",
    "OddEulerProduct": "ee3c4137627bc12257c1c82769aa1337910c2b6264be58a679f48c3c801e6f70",
}
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PREFIX = "MathFleet.W406.TraceRatio."
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()

def check(names, libs):
    lean = Path(shutil.which("lean")).resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.33.1," not in version or PIN not in version:
        raise ValueError("Unexpected native toolchain " + version)
    failed = False
    for name in names:
        source = STAGE / "MathFleet" / "W406" / (name + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(SOURCE / (name + ".lean"), source)
        if digest(source) != EXPECTED[name]:
            raise ValueError("Input differs from the source-pinned theorem " + name)
        output = source.with_suffix(".olean")
        command = [str(lean), "--root=" + str(STAGE), "-DwarningAsError=true", "-o", str(output), str(source)]
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(str(p) for p in [STAGE, *libs, lean.parent.parent / "lib/lean"])}
        stdout = RESULT / (name + ".log")
        began = time.monotonic()
        with stdout.open("wb") as log:
            try:
                result = subprocess.run(command, cwd=STAGE, stdout=log, stderr=subprocess.STDOUT, env=env, timeout=170)
                status = result.returncode
            except subprocess.TimeoutExpired:
                status = "timeout"
        expected_theorems = [PREFIX + n for n in re.findall(r"^#print axioms\s+(\S+)", source.read_text(), re.M)]
        printed = stdout.read_text(errors="replace")
        print(printed, flush=True)
        axioms = {}
        for theorem in expected_theorems:
            hits = re.findall("^'" + re.escape(theorem) + r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$", printed, re.M)
            if len(hits) == 1:
                ax = [n.strip() for n in hits[0][1].split(",") if n.strip()]
                if set(ax) <= ALLOWED:
                    axioms[theorem] = ax
        accepted = status == 0 and output.exists() and bool(expected_theorems) and len(axioms) == len(expected_theorems)
        receipt = {"source":name,"source_sha256":digest(source),"version":version,"compiler_sha256":digest(lean),
                   "command":command,"seconds":round(time.monotonic()-began,3),"exit":status,"axioms":axioms,
                   "stdout_sha256":digest(stdout),"accepted":accepted,"object_sha256":digest(output) if output.exists() else None}
        if name != "TraceRatio":
            receipt["trace_dependency_object_sha256"] = digest(source.parent / "TraceRatio.olean")
        (RESULT / (name + ".json")).write_text(json.dumps(receipt, indent=2)+"\n")
        print(json.dumps(receipt),flush=True)
        failed |= not accepted
    if failed:
        raise SystemExit(1)

if __name__ == "__main__":
    RESULT.mkdir(exist_ok=True)
    if sys.argv[1] == "core":
        check(["TraceRatio"], [])
    elif sys.argv[1] == "mathlib":
        mathlib = WORK / "mathlib"
        paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=mathlib,text=True).strip()
        roots = [(mathlib / item).resolve() for item in paths.split(os.pathsep) if item]
        check(["RegisteredTrace","OddEulerProduct"],roots)
    else:
        raise ValueError("Expected core or mathlib")
