"""Replay each Hamiltonian completion certificate under the registered Mathlib kernel."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

worker, out = (Path(arg).resolve() for arg in sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
manifest = json.loads((worker/"checker/sixteen-kernel-sources.json").read_bytes())
subprocess.run(["node", str(worker/"search/sixteen_cycle_rows.mjs"), str(out)], check=True)
original = json.loads((worker/"checker/sixteen-cycle-rows.json").read_bytes())
if json.loads((out/"generated.json").read_bytes()) != original:
    raise ValueError("the 35,295 extension certificates differ from the recorded replay")
for name, row in manifest.items():
    target = out/(name+".lean")
    if row["source"] != "@generated":
        target.write_bytes((worker/row["source"]).read_bytes())
    if hashlib.sha256(target.read_bytes()).hexdigest() != row["sha256"]:
        raise ValueError("wrong source at " + name)

env = dict(os.environ)
env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
compiler = shutil.which("lean")
version = subprocess.check_output([compiler, "--version"], cwd=out, env=env, text=True).strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("compiler changed")
records = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}

def compile_one(name):
    if any(not records.get(dep, {}).get("accepted") for dep in manifest[name]["imports"]):
        return {"accepted": False, "reason": "a prerequisite did not compile"}
    source = out/(name+".lean")
    exports = re.findall(r"^#print axioms (\S+)", source.read_text("utf8"), re.M)
    args = [compiler, "-j1"]
    if manifest[name]["source"] == "@generated" or manifest[name]["source"].startswith("exact-witnesses/"):
        args.append("-DwarningAsError=true")
    args += ["-o",name+".olean",name+".lean"]
    stdout, stderr = out/(name+".stdout"), out/(name+".stderr")
    with stdout.open("wb") as log, stderr.open("wb") as err:
        try:
            result = subprocess.run(args, cwd=out, env=env, stdout=log, stderr=err, timeout=1800)
            exit_code = result.returncode
        except subprocess.TimeoutExpired:
            exit_code = 124
    text = stdout.read_text("utf8", errors="backslashreplace")
    messages = stderr.read_text("utf8", errors="backslashreplace")
    print(text, messages, sep="\n", flush=True)
    axioms = {}
    for declaration in exports:
        match = re.search(r"'"+re.escape(declaration)+r"' depends on axioms: \[([^\]]*)\]", text)
        if match:
            axioms[declaration] = [x.strip() for x in match[1].split(",") if x.strip()]
        elif "'"+declaration+"' does not depend on any axioms" in text:
            axioms[declaration] = []
    obj = out/(name+".olean")
    accepted = exit_code == 0 and obj.is_file() and len(axioms) == len(exports) and all(set(a) <= allowed for a in axioms.values())
    record = {"accepted": accepted, "command": args, "exit": exit_code, "version": version, "axioms": axioms,
              "source_sha256":manifest[name]["sha256"], "olean_sha256":hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    print("W402_SIXTEEN_KERNEL "+json.dumps({"module":name, **record}), flush=True)
    return record

def enter(name, record):
    records[name] = record
    (out/"results.json").write_text(json.dumps(records, indent=2)+"\n")
    if not record["accepted"]:
        print("W402_SIXTEEN_DIAGNOSTIC", name, record, flush=True)

for name in ["DegreeGrowth","NamedSearch","MarkedCopy","SquareCounting","CycleWitness","RowCertificate","ShortRow","Ring16Placement"]:
    enter(name, compile_one(name))
if records["ShortRow"]["accepted"]:
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        futures = {pool.submit(compile_one, "Arc"+str(k)):"Arc"+str(k) for k in range(1,9)}
        for future in concurrent.futures.as_completed(futures):
            enter(futures[future], future.result())
enter("ShortenSixteen", compile_one("ShortenSixteen"))
if not records["ShortenSixteen"]["accepted"]:
    raise SystemExit(1)
