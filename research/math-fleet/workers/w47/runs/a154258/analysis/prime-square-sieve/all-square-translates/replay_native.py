"""Replay exact generated Lean modules in transitive dependency order with stock Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sources", type=Path)
parser.add_argument("artifacts", type=Path)
parser.add_argument("targets", nargs="+")
parser.add_argument("--lean", default="lean")
args = parser.parse_args()
source = args.sources.resolve()
build = args.artifacts.resolve()
build.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
env["LEAN_PATH"] = str(build) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
version = subprocess.check_output([args.lean, "--version"], env=env, text=True).strip()
if not re.search(r"version 4\.33\.1\b", version):
    sys.exit("Expected the repository's Lean 4.33.1 toolchain. The supplied executable reports " + version)
verified = {}
visiting = set()
imports = re.compile(rb"(?m)^(?:public )?import ([\w.]+)\s*$")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def module(name):
    if name in verified:
        return verified[name]
    if name in visiting:
        raise ValueError("Cyclic dependency involving " + name)
    visiting.add(name)
    src = source / (name + ".lean")
    content = src.read_bytes()
    requires = {}
    for full in imports.findall(content):
        dep = full.decode()
        if (source / (dep + ".lean")).is_file():
            requires[dep] = module(dep)
    inputs = {"source_sha256": digest(content), "dependencies": requires, "lean": version}
    fingerprint = digest(json.dumps(inputs, sort_keys=True).encode())
    receipt = build / (name + ".receipt.json")
    obj = build / (name + ".olean")
    if receipt.is_file() and obj.is_file():
        old = json.loads(receipt.read_bytes())
        if old.get("exit") == 0 and old.get("fingerprint") == fingerprint and old.get("object_sha256")==digest(obj.read_bytes()):
            visiting.remove(name)
            verified[name] = fingerprint
            return fingerprint
    command = [args.lean, "-j1", "-DwarningAsError=true", "-o", str(obj), src.name]
    start = time.monotonic()
    run = subprocess.run(command, cwd=source, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    result = {**inputs, "fingerprint":fingerprint, "command":command, "cwd":str(source),
              "exit":run.returncode, "seconds":round(time.monotonic()-start,3),
              "stdout":run.stdout.decode(errors="replace")}
    if run.returncode == 0:
        result["object_sha256"]=digest(obj.read_bytes())
    temp = receipt.with_suffix(".tmp")
    temp.write_text(json.dumps(result, indent=2)+"\n")
    temp.replace(receipt)
    print(name, run.returncode, result["seconds"], flush=True)
    if run.returncode:
        sys.stderr.write(result["stdout"])
        raise SystemExit(run.returncode if run.returncode>0 else 128-run.returncode)
    visiting.remove(name)
    verified[name] = fingerprint
    return fingerprint

for target in args.targets:
    module(target)
print(f"Verified {len(verified)} distinct modules with {version}.", flush=True)
