"""Compile ordinary Lean modules and validate complete checker receipts."""

from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time


root = Path(__file__).resolve().parent.parent
build = root / "build"
output = root / "balanced/strict"
output.mkdir(exist_ok=True)
lean = root.parent / "toolchain/lean-4.33.1-linux/bin/lean"
environment = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [output, build]))}
approved_axioms = {"propext", "Classical.choice", "Quot.sound"}
version = subprocess.run([str(lean), "--version"], text=True, capture_output=True, check=True).stdout.strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


for name in sys.argv[1:]:
    source_bytes = (build / (name + ".lean")).read_bytes()
    expected = re.findall(rb"^#print axioms\s+(\S+)", source_bytes, re.MULTILINE)
    if not expected:
        raise RuntimeError(f"{name} has no explicit axiom audits")
    source = output / (name + ".lean")
    temporary_source = source.with_suffix(".pending.lean")
    temporary_source.write_bytes(source_bytes)
    if temporary_source.read_bytes() != source_bytes:
        raise RuntimeError(f"{name} source write was incomplete")
    temporary_source.replace(source)
    object_path = output / (name + ".pending.olean")
    object_path.unlink(missing_ok=True)
    command = [str(lean), "-DwarningAsError=true", "-j1", "-M1024", "-o", object_path.name, source.name]
    started = time.monotonic()
    cpu_before = os.times()
    log_path = output / (name + ".log")
    print("Checking", name, flush=True)
    with log_path.open("w") as log:
        process = subprocess.run(command, cwd=output, env=environment, stdout=log, stderr=subprocess.STDOUT)
    stdout = log_path.read_text()
    cpu_after = os.times()
    audits = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", stdout)
    problems = []
    if process.returncode:
        problems.append(f"Lean exited with status {process.returncode}")
    if source.read_bytes() != source_bytes:
        problems.append("source changed during compilation")
    if not object_path.exists() or object_path.stat().st_size < 64:
        problems.append("compiled object is absent or incomplete")
    if len(audits) != len(expected):
        problems.append("axiom audit output is incomplete")
    for target in expected:
        target = target.decode()
        if not any(actual == target or actual.endswith("." + target) for actual, _ in audits):
            problems.append(f"missing axiom audit for {target}")
    for target, raw_axioms in audits:
        axioms = {item.strip() for item in raw_axioms.split(",") if item.strip()}
        if axioms - approved_axioms:
            problems.append(f"unapproved axioms for {target}")
    if re.search(r"\b(?:error|warning):", stdout):
        problems.append("checker emitted a diagnostic")
    record = {
        "command": command,
        "lean_version": version,
        "source_sha256": digest(source_bytes),
        "exit_status": process.returncode,
        "stdout": stdout,
        "seconds": time.monotonic() - started,
        "cpu_seconds": cpu_after.children_user + cpu_after.children_system -
            cpu_before.children_user - cpu_before.children_system,
        "accepted": not problems,
        "rejection_reasons": problems,
        "axiom_audits": [{"declaration": target, "axioms": raw} for target, raw in audits],
    }
    if object_path.exists():
        object_bytes = object_path.read_bytes()
        record["olean_sha256"] = digest(object_bytes)
        record["olean_bytes"] = len(object_bytes)
    receipt = output / (name + ".json")
    temporary_receipt = receipt.with_suffix(".pending.json")
    temporary_receipt.write_text(json.dumps(record, indent=2) + "\n")
    if json.loads(temporary_receipt.read_text()) != record:
        raise RuntimeError(f"{name} receipt write was incomplete")
    temporary_receipt.replace(receipt)
    if problems:
        raise RuntimeError(f"{name} rejected: {problems}")
    object_path.replace(output / (name + ".olean"))
    print(name, "accepted", stdout, flush=True)
