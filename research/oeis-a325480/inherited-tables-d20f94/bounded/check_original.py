#!/usr/bin/env python3
"""Compile the original full oracle and replay every object against Lean's kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import re
import subprocess
import tarfile
import tempfile
import time
from urllib.request import urlopen

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--receipt", type=Path, required=True)
parser.add_argument("--results", type=Path, required=True)
parser.add_argument("--archives", type=Path, help="preexisting immutable archives for offline use")
args = parser.parse_args()
old = json.loads(args.receipt.read_text())
out = args.results.resolve()
out.mkdir(parents=True, exist_ok=True)
results = {"source_author": old["source_owner"], "source_commit": old["source_commit"],
           "registered_target": old["registered_target"], "registered_H2_checked": False,
           "direct_authenticator_received": False, "modules": []}
receipt = out / "native-authenticator.json"

def sync():
    receipt.write_text(json.dumps(results, indent=2) + "\n")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def check(command, log_name, cwd, env):
    log = out / (log_name + ".log")
    t = time.monotonic()
    with log.open("wb") as stream:
        proc = subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    report = {"command": [str(x) for x in command], "exit": proc.returncode,
              "wall_seconds": round(time.monotonic() - t, 3), "log": log.name,
              "log_sha256": sha(log.read_bytes())}
    print(log_name, proc.returncode, report["wall_seconds"], flush=True)
    return report

lean = shutil.which("lean")
if not lean:
    raise RuntimeError("lean is absent from PATH")
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise RuntimeError("unexpected compiler: " + version)
prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
checker = Path(shutil.which("leanchecker") or prefix / "bin/leanchecker")
results["compiler"] = version
results["workflow_sha"] = os.environ.get("GITHUB_SHA")
results["workflow_run"] = os.environ.get("GITHUB_RUN_ID")
results["workflow_attempt"] = os.environ.get("GITHUB_RUN_ATTEMPT")
results["archive_sha256"] = {}
sync()
with tempfile.TemporaryDirectory() as folder:
    work = Path(folder)
    plan = {m["name"]: m["source_sha256"] for m in old["core_modules"]}
    plan["Owner36InheritedAuthenticator"] = old["independent_integer_result"]["source_sha256"]
    for archive, names in [(old["cofactor_archive"], list(plan)[:-1]), (old["word_archive"], list(plan)[-1:])]:
        path = Path(archive["path"])
        blob = work / path.name
        if args.archives:
            raw = (args.archives / path.name).read_bytes()
        else:
            link = "https://raw.githubusercontent.com/tharunekam/math-work/" + old["source_commit"] + "/" + path.as_posix()
            with urlopen(link, timeout=120) as response:
                raw = response.read()
        if sha(raw) != archive["sha256"]:
            raise ValueError("archive hash mismatch: " + path.name)
        blob.write_bytes(raw)
        results["archive_sha256"][path.name] = sha(raw)
        with tarfile.open(blob) as payload:
            for name in names:
                source = payload.extractfile(name + ".lean").read()
                if sha(source) != plan[name]:
                    raise ValueError("source hash mismatch: " + name)
                (work / (name + ".lean")).write_bytes(source)
    diagnostic = "InheritedOracleAxioms"
    witness = ("import Owner36InheritedAuthenticator\n"
               "#check Owner36FullChecks.allAuthentic\n"
               "#print axioms Owner36FullChecks.allAuthentic\n")
    (work / (diagnostic + ".lean")).write_text(witness)
    plan[diagnostic] = sha(witness.encode())
    compile_env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
    compile_env["PATH"] = str(prefix / "bin") + os.pathsep + compile_env.get("PATH", "")
    for name, digest in plan.items():
        row = {"name": name, "source_sha256": digest}
        results["modules"].append(row)
        sync()
        obj = work / (name + ".olean")
        row["compile"] = check([lean, "--root=.", "-j1", "-DElab.async=false",
                                "-DwarningAsError=true", "-o", obj.name, name + ".lean"],
                               name + "-compile", work, compile_env)
        sync()
        if row["compile"]["exit"] != 0 or not obj.is_file() or obj.stat().st_size == 0:
            raise RuntimeError("compiler did not produce a checked object: " + name)
        row["object_sha256"] = sha(obj.read_bytes())
        shutil.copyfile(obj, out / obj.name)
        row["checker"] = check([checker, name], name + "-independent-check", work, compile_env)
        sync()
        if row["checker"]["exit"] != 0:
            raise RuntimeError("independent checker failed: " + name)
    ax = (out / (diagnostic + "-compile.log")).read_text()
    norm = " ".join(ax.split())
    audited = re.search(r"'Owner36FullChecks\.allAuthentic' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", norm)
    if not audited or set(audited.group(1).split(", ") if audited.group(1) else []) - {"propext","Classical.choice","Quot.sound"} or "sorryAx" in ax:
        raise RuntimeError("unexpected axiom diagnostic: " + ax)
    results["axiom_diagnostic"] = ax
    results["direct_authenticator_received"] = True
    sync()
