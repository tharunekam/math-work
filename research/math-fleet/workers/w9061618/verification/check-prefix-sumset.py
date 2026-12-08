"""Replay the dependency closure of the prefix sumset criterion with the pinned release."""
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

repo = Path.cwd()
root = repo / "research/math-fleet/workers/w9061618/research"
artifacts = repo / "result"
objects = artifacts / "compiled"
objects.mkdir(parents=True, exist_ok=True)
source_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
lean_version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in lean_version:
    raise RuntimeError(lean_version)
roots = ["PrefixEnergyCriterion"]
ordered = []
pending = set()
def visit(module):
    if module in ordered:
        return
    if module in pending:
        raise RuntimeError(f"Import cycle at {module}")
    pending.add(module)
    path = root / (module + ".lean")
    for imported in re.findall(r"^import ([\w.]+)$", path.read_text(), re.MULTILINE):
        if imported.startswith(("Init.", "Lean.", "Std.")) or imported in {"Init", "Lean", "Std"}:
            continue
        visit(imported)
    pending.remove(module)
    ordered.append(module)
for item in roots:
    visit(item)
receipt = {"source_commit": source_sha, "lean": lean_version, "roots": roots, "modules": []}
environment = dict(os.environ, LEAN_PATH=str(objects), LEAN_NUM_THREADS="1")
for name in ordered:
    source = root / (name + ".lean")
    output = objects / (name + ".olean")
    command = ["lean", "-j1", "-DElab.async=false", "-DautoImplicit=false",
               "-DwarningAsError=true", "--json", "-o", str(output), source.name]
    run = subprocess.run(command, cwd=root, env=environment, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(name, run.stdout, flush=True)
    messages = [json.loads(line) for line in run.stdout.splitlines() if line.strip().startswith("{")]
    audits = [m.get("data", "") for m in messages if "axiom" in m.get("data", "")]
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    invalid = [a for a in audits if "depends on axioms:" in a and
               set(re.search(r"\[([^\]]*)\]", a).group(1).split(", ")) - allowed]
    record = {"module": name, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "command": command, "exit_code": run.returncode, "stdout": run.stdout, "audits": audits}
    receipt["modules"].append(record)
    if output.is_file():
        record["olean_sha256"] = hashlib.sha256(output.read_bytes()).hexdigest()
    (artifacts / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if run.returncode or invalid or "sorryAx" in run.stdout or not output.is_file() or output.stat().st_size < 64:
        raise RuntimeError(f"Failed kernel verification for {name}")
    if name in roots and len(audits) != 3:
        raise RuntimeError(f"Expected three root declaration audits for {name}")
print("Verified", len(ordered), "source modules on", lean_version)
