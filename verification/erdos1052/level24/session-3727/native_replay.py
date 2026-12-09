"""Replay source-bound Lean modules and record complete output from each process."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument("phase", choices=["arithmetic", "support", "applications", "audit"])
args = parser.parse_args()
here = Path.cwd()
request = json.loads(Path("request.json").read_text())
bindings = json.loads(Path("bindings.json").read_text())
output = Path("receipts")
output.mkdir(exist_ok=True)
results = {}
report = {"phase": args.phase, "work_commit": bindings["ref"], "sources": {}, "commands": results}

def save():
    (output / (args.phase + ".json")).write_text(json.dumps(report, indent=2) + "\n")

def run(label, command):
    start = time.monotonic()
    print(label, flush=True)
    result = subprocess.run(command, capture_output=True)
    results[label] = {"argv": command, "cwd": str(here), "seconds": round(time.monotonic() - start, 3), "exit": result.returncode, "stdout": result.stdout.decode(), "stderr": result.stderr.decode()}
    save()
    if result.returncode:
        print(result.stdout.decode() + result.stderr.decode(), flush=True)
        sys.exit(1)
    return result.stdout.decode()

def audit(selected):
    names = [module + "." + name for module in selected for name in request["theorems"][module]]
    audit_text = "".join("import " + module + "\n" for module in selected)
    audit_text += "\n/-! Audit the requested Erdős 1052 prime-half declarations. -/\n\n"
    audit_text += "".join("#print axioms " + name + "\n" for name in names)
    audit_path = "Audit" + args.phase.title() + ".lean"
    Path(audit_path).write_text(audit_text)
    response = run("axioms", ["lean", "-j1", "-DwarningAsError=true", audit_path])
    found = {}
    for name in names:
        signature = "'" + name + "' "
        match = re.search(re.escape(signature) + r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", response)
        if not match:
            raise ValueError("Missing axiom report for " + name)
        found[name] = [s.strip() for s in (match[1] or "").split(",") if s.strip()]
        if set(found[name]) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axiom for " + name)
    report["axioms"] = found
    save()

runtime = run("lean-version", ["lean", "--version"])
assert "4.33.1" in runtime and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in runtime
pure = set()
registered = set()
for module in bindings["order"]:
    source = Path(module + ".lean").read_bytes()
    sha = hashlib.sha256(source).hexdigest()
    blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    assert blob == bindings["blobs"][module]
    assert request["sha256"].get(module, sha) == sha
    report["sources"][module] = {"git_blob": blob, "sha256": sha}
    if re.search(rb"(?m)^\s*(?:public )?import OMAReductions", source) or set(bindings["graph"][module]) & registered:
        registered.add(module)
    if set(bindings["graph"][module]) <= pure and not re.search(rb"(?m)^\s*(?:public )?import (?:Mathlib|OMAReductions)", source):
        pure.add(module)
save()
if args.phase == "arithmetic":
    selected = [m for m in bindings["order"] if m in pure]
elif args.phase == "support":
    selected = [m for m in bindings["order"] if m not in pure and m not in registered]
elif args.phase == "applications":
    selected = [m for m in bindings["order"] if m not in pure]
else:
    selected = []
for module in selected:
    run("compile-" + module, ["lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"])
if args.phase == "support":
    for module in selected:
        run("kernel-" + module, ["leanchecker", "-v", module])
elif args.phase != "applications":
    named = [m for m in request["theorems"] if args.phase == "audit" or m in pure]
    for module in named:
        run("kernel-" + module, ["leanchecker", "-v", module])
    audit(named)
report["passed"] = True
save()
