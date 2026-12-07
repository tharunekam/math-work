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
    "PredecessorSupport": "e0beb6afd9c43209ef5db2d8e80ebb3ea7910c3bec4e0b031d2ab17824d90168",
    "PredecessorCoordinates": "58b8a559fa9b6a4f882cec84297b3b976d0fad502bd9b9c6606598cded6f536a",
    "RegisteredEndpoint": "808f0a968c6c9dc73f1e3eae1311a47dd7ef3b9ddfef12a228bb2dfce6f4c819",
    "FastEndpoint": "e8b19f7aac8ff7757d422f6067068c1466d34d432d49a6da447d4ae7e7a101c8",
    "TokenConservation": "c47dbd1e98d884638ba9cf0f639ef900fd8bbb8dbf590a25fef88f1d1af66ca2",
    "RecipeFeasibility": "ea0291efbfdd48f3637442f6c3309e036e5d83d4b7f32907f61fd74ab2fbd4be",
    "TraceRatio": "8786b83ffe76dd202a31ebf8540947aecdfed156d74b3775e30d42ee87cb6455",
    "RegisteredTrace": "fe01cac5706910a1448900f94eb95e35349de9c6fa5ce11676bb3973703d23fc",
    "OddEulerProduct": "ee3c4137627bc12257c1c82769aa1337910c2b6264be58a679f48c3c801e6f70",
}
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
NAMESPACES = {
    "PredecessorSupport": "MathFleet.W406.PredecessorSupport",
    "PredecessorCoordinates": "MathFleet.W406.PredecessorSupport",
    "TraceRatio": "MathFleet.W406.TraceRatio",
    "RegisteredTrace": "MathFleet.W406.TraceRatio",
    "OddEulerProduct": "MathFleet.W406.TraceRatio",
    "RegisteredEndpoint": "MathFleet.W406.RegisteredEndpoint",
    "FastEndpoint": "MathFleet.W406.RegisteredEndpoint",
    "TokenConservation": "MathFleet.W406.RegisteredEndpoint",
    "RecipeFeasibility": "MathFleet.W406.RegisteredEndpoint"
}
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
                result = subprocess.run(command, cwd=STAGE, stdout=log, stderr=subprocess.STDOUT, env=env, timeout=420)
                status = result.returncode
            except subprocess.TimeoutExpired:
                status = "timeout"
        expected_theorems = [NAMESPACES[name] + "." + n for n in re.findall(r"^#print axioms\s+(\S+)", source.read_text(), re.M)]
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
        imports = re.findall(r"^import MathFleet\.W406\.(\w+)$", source.read_text(), re.M)
        receipt["local_dependency_object_sha256"] = {
            dep: digest(source.parent / (dep + ".olean")) for dep in imports
            if (source.parent / (dep + ".olean")).exists()
        }
        (RESULT / (name + ".json")).write_text(json.dumps(receipt, indent=2)+"\n")
        print(json.dumps(receipt),flush=True)
        failed |= not accepted
    if failed:
        raise SystemExit(1)

if __name__ == "__main__":
    RESULT.mkdir(exist_ok=True)
    if sys.argv[1] == "core":
        check(["TraceRatio"], [])
    elif sys.argv[1] in ("mathlib", "history"):
        mathlib = WORK / "mathlib"
        paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=mathlib,text=True).strip()
        roots = [(mathlib / item).resolve() for item in paths.split(os.pathsep) if item]
        if sys.argv[1] == "mathlib":
            check(["RegisteredTrace", "OddEulerProduct"], roots)
        else:
            check(["PredecessorSupport", "PredecessorCoordinates", "RegisteredEndpoint",
                   "FastEndpoint", "TokenConservation", "RecipeFeasibility"], roots)
    else:
        raise ValueError("Expected core, mathlib or history")
