#!/usr/bin/env python3
"""Strict stock compilation and independent kernel replay of the exact lower bridge."""
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
BUILD = HERE / "build"
RUNTIME = Path(os.environ.get("ENDPOINT_LEAN_RUNTIME", str(ROOT.parent / "lean-runtime" / "lean-4.33.1-linux")))
NAMES = ["EndpointGapInvolution3727", "DecreasingPairWeight7759",
         "EndpointWeightCore7759", "EndpointMassLower7759"]
OWNED = ["EndpointWeightCore7759", "EndpointMassLower7759"]
BUILD.joinpath("lemmas").mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env["PATH"] = str(RUNTIME / "bin") + os.pathsep + env.get("PATH", "")
env["LEAN_PATH"] = str(BUILD)

def identity(path):
    content = path.read_bytes()
    return {"bytes": len(content), "sha256": sha256(content).hexdigest()}

sources = [{"path": "lemmas/" + name + ".lean",
            **identity(ROOT / "lemmas" / (name + ".lean"))} for name in NAMES]
public_names = []
for name in OWNED:
    source = (ROOT / "lemmas" / (name + ".lean")).read_text()
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", source)
    public_names.extend(name + "." + decl for decl in re.findall(r"^theorem (\w+)", source, re.M))
assert len(public_names) == 22
audit = ["import lemmas.EndpointMassLower7759", "",
         "/-! Exact definitions, public theorem types and allowed-axiom audit. -/", ""]
for name in ["positiveLabels", "weight", "endpointMass", "markPrefix", "population", "markWeight"]:
    audit.append("#print EndpointWeightCore7759." + name)
for name in public_names:
    audit.extend(["#check " + name, "#print axioms " + name])
(HERE / "Audit.lean").write_text("\n".join(audit) + "\n")

receipt = {
    "session": "sess-20261211-2243-7759",
    "scope": "Exact finite endpoint-mass lower bridge with original consistency and mark predicates.",
    "git_base": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
    "sources": sources, "owned_public_theorems": public_names,
    "compiler": {"path": str(RUNTIME / "bin/lean"), **identity(RUNTIME / "bin/lean")},
    "kernel_checker": {"path": str(RUNTIME / "bin/leanchecker"), **identity(RUNTIME / "bin/leanchecker")},
    "environment": {"LEAN_PATH": str(BUILD)}, "commands": []}

def run(label, argv, cwd):
    start = datetime.now(timezone.utc).isoformat()
    before = time.monotonic()
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True)
    elapsed = time.monotonic() - before
    streams = {}
    for kind, content in [("stdout", result.stdout), ("stderr", result.stderr)]:
        path = HERE / (label + "." + kind + ".log")
        path.write_bytes(content)
        streams[kind] = {"path": path.name, **identity(path)}
    receipt["commands"].append({"label": label, "argv": argv, "cwd": str(cwd),
        "started_at": start, "finished_at": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": elapsed, "exit_code": result.returncode, **streams})
    (HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"{label}: exit {result.returncode}, {elapsed:.3f}s", flush=True)
    if result.returncode:
        print(result.stdout.decode(errors="replace"), end="")
        print(result.stderr.decode(errors="replace"), end="")
        raise SystemExit(result.returncode)

strict = ["-j1", "-DElab.async=false", "-DwarningAsError=true"]
run("version", [str(RUNTIME / "bin/lean"), "--version"], ROOT)
for name in NAMES:
    run("compile-" + name, [str(RUNTIME / "bin/lean"), *strict, "-o",
        str(BUILD / "lemmas" / (name + ".olean")), "lemmas/" + name + ".lean"], ROOT)
run("audit", [str(RUNTIME / "bin/lean"), *strict, "Audit.lean"], HERE)
for name in NAMES:
    run("kernel-" + name, [str(RUNTIME / "bin/leanchecker"), "-v", "lemmas." + name], ROOT)
for src in sources:
    assert identity(ROOT / src["path"]) == {k: src[k] for k in ("bytes", "sha256")}
receipt["objects"] = [{"path": "build/lemmas/" + name + ".olean",
    **identity(BUILD / "lemmas" / (name + ".olean"))} for name in NAMES]
text = (HERE / "audit.stdout.log").read_text()
reports = {name: [x.strip() for x in ax.split(",") if x.strip()]
    for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    assert name not in reports
    reports[name] = []
assert set(reports) == set(public_names)
assert all(set(ax) <= {"propext", "Classical.choice", "Quot.sound"} for ax in reports.values())
receipt["axiom_reports"] = reports
receipt["audit_source"] = {"path": "Audit.lean", **identity(HERE / "Audit.lean")}
receipt["result"] = "EXACT_LOWER_BRIDGE_STRICT_AND_KERNEL_ACCEPTED"
(HERE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(receipt["result"], flush=True)
