#!/usr/bin/env python3
"""Retain raw development commands for the exact owned row649 certificate.

This is a development compilation receipt. The separate frozen verification
runner supplies independent native kernel replay and named axiom/type gates.
"""
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "lean-minimal/bin/lean"
LOG = ROOT / "development-logs"
LOG.mkdir(exist_ok=True)
ENV = {"PATH": str(LEAN.parent) + ":/usr/bin:/bin", "LEAN_PATH": str(ROOT),
       "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}
STRICT = [str(LEAN), "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-M3500"]
receipt = {"session_id": "sess-20261214-0603-7a76",
           "claim_commit": "084e604b6df703548e387a6c533425f8db8548c4",
           "scope": "Exact original row649, Ordinary21997, position734 only",
           "status": "running", "independent_native_replay": "pending separate harness",
           "commands": []}


def save():
    (ROOT / "development-receipts.json").write_text(json.dumps(receipt, indent=2) + "\n")


def run(label, argv, source=None):
    n = len(receipt["commands"])
    output = LOG / f"{n:02}-{label}.stdout"
    error = LOG / f"{n:02}-{label}.stderr"
    record = {"label": label, "argv": argv, "cwd": str(ROOT), "environment": ENV,
              "started_utc": datetime.now(timezone.utc).isoformat(),
              "stdout": str(output.relative_to(ROOT)), "stderr": str(error.relative_to(ROOT)),
              "timeout_seconds": 300, "status": "running"}
    if source:
        record["source"] = source
        record["source_sha256"] = hashlib.sha256((ROOT / source).read_bytes()).hexdigest()
    receipt["commands"].append(record)
    save()
    print("START " + label, flush=True)
    start = time.monotonic()
    with output.open("wb") as out, error.open("wb") as err:
        p = subprocess.Popen(argv, cwd=ROOT, env=ENV, stdout=out, stderr=err,
                             stdin=subprocess.DEVNULL, start_new_session=True)
        try:
            code = p.wait(timeout=300)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGTERM)
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
            record["timed_out"] = True
            code = p.returncode
    record.update({"exit_code": code, "elapsed_seconds": time.monotonic() - start,
                   "finished_utc": datetime.now(timezone.utc).isoformat(),
                   "status": "passed" if code == 0 and not record.get("timed_out") else "failed",
                   "stdout_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
                   "stderr_sha256": hashlib.sha256(error.read_bytes()).hexdigest()})
    save()
    print(f"END {label} exit={code} seconds={record['elapsed_seconds']:.3f}", flush=True)
    if record["status"] != "passed":
        receipt["status"] = "failed"
        save()
        print(output.read_text() + error.read_text(), flush=True)
        raise SystemExit(1)


def compile_source(source):
    run("compile-" + Path(source).stem,
        STRICT + ["-o", str(Path(source).with_suffix(".olean")), source], source)


run("lean-version", [str(LEAN), "--version"])
reuse = json.loads((ROOT / "development-dependency-reuse.json").read_text())
for obj in reuse["objects"]:
    assert hashlib.sha256((ROOT / obj["path"]).read_bytes()).hexdigest() == obj["sha256"]
receipt["dependency_object_reuse"] = reuse
save()
run("untrusted-cursor-generation", STRICT + ["--run", "GenerateRow649.lean"], "GenerateRow649.lean")
run("emit-modules", ["/usr/bin/python3", "generate_modules.py"], "generate_modules.py")
prefix = "lemmas/E1052Session7a76/Row649/"
compile_source(prefix + "Cursors.lean")
for i in range(20):
    compile_source(prefix + f"Segment{i:02}.lean")
compile_source(prefix + "Final.lean")
receipt["status"] = "all_candidate_compilations_passed"
receipt["completed_utc"] = datetime.now(timezone.utc).isoformat()
save()
print("ALL22 NEW CANDIDATE MODULES STRICTLY COMPILED WITH AUTHENTICATED INPUT OBJECTS; independent verification pending", flush=True)
