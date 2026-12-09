"""Compile the fixed rank-eight corpus, retaining each Lean invocation and result."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

work = Path.cwd()
receipts = work.parent / "results"
proofs = [f"EightWitness{i:02d}" for i in range(16)]
dependencies = {
    "ExactPartition": [],
    "SevenEnumerate": ["ExactPartition"],
    "EightFiniteForms": ["SevenEnumerate"],
    "EightCatalogue": ["EightFiniteForms"],
    "EightBundle": ["EightCatalogue"],
    **{name: ["EightBundle"] for name in proofs},
    "EightAllWitnesses": proofs,
    "EightGraph": [],
    "AllEightGraphs": ["EightGraph"],
    "EightMarkings": [],
    "EightPruned": ["EightMarkings"],
}

if len(sys.argv) > 1:
    dependencies = {}
    def include_module(name):
        if name in dependencies:
            return
        source = (work / (name + ".lean")).read_text(encoding="utf-8")
        imports = re.findall(r"^import\s+(\w+)\s*$", source, re.M)
        dependencies[name] = [dep for dep in imports if (work / (dep + ".lean")).exists()]
        for dep in dependencies[name]:
            include_module(dep)
    for requested in sys.argv[1:]:
        include_module(requested)

axiom_targets = {"EightAllWitnesses": "every_eighth_form_classified",
                 "AllEightGraphs": "all_eight_graphs",
                 "EightRegisteredForms": "registered_eight_forms",
                 "EightRegisteredModels": "registered_eight_models"}

def compile_module(name):
    source = work / (name + ".lean")
    args = ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", source.name]
    started = datetime.now(timezone.utc).isoformat()
    tick = monotonic()
    print(f"Starting {name}", flush=True)
    with (receipts / (name + ".log")).open("wb") as log:
        result = subprocess.run(args, stdout=log, stderr=subprocess.STDOUT)
    output = (receipts / (name + ".log")).read_bytes()
    receipt = {
        "module": name, "source_sha256": sha256(source.read_bytes()).hexdigest(),
        "command": args, "started_at": started, "seconds": round(monotonic() - tick, 3),
        "exit": result.returncode, "output_sha256": sha256(output).hexdigest(),
    }
    status = result.returncode == 0
    if name in axiom_targets and status:
        goal = axiom_targets[name]
        report = output.decode("utf-8", errors="replace")
        declarations = re.findall(r"'[^']*\." + goal + r"' (does not depend on any axioms|depends on axioms:)", report)
        extras = [token.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", report)
                  for token in group.split(",") if token.strip() not in {"propext","Classical.choice","Quot.sound"}]
        receipt.update(axiom_report_found=bool(declarations), unapproved_dependencies=extras)
        status = bool(declarations) and not extras
    (receipts / (name + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt), flush=True)
    if output:
        print(output.decode("utf-8", errors="replace"), flush=True)
    return status

pending = dict(dependencies)
finished = {}
running = {}
with ThreadPoolExecutor(max_workers=2) as pool:
    while pending or running:
        for name, needs in list(pending.items()):
            if any(dep in finished and not finished[dep] for dep in needs):
                print(f"Blocked {name} by failed prerequisite", flush=True)
                finished[name] = False
                del pending[name]
            elif len(running) < 2 and all(finished.get(dep) for dep in needs):
                running[pool.submit(compile_module, name)] = name
                del pending[name]
        if running:
            ready, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in ready:
                finished[running.pop(future)] = future.result()
        elif pending:
            if all(any(dep in finished and not finished[dep] for dep in needs) for needs in pending.values()):
                continue
            raise RuntimeError(f"Unresolvable dependency graph: {pending}")
(receipts / "module-status.json").write_text(json.dumps(finished, indent=2) + "\n")
sys.exit(0 if all(finished.values()) else 1)
