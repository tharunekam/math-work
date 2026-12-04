#!/usr/bin/env python3
"""Check this research helper with pinned Lean and preserve its complete audit receipt."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time

RUN = Path(__file__).resolve().parent.parent
SOURCE = RUN / "PinAnnuli.lean"
RECEIPTS = RUN / "receipts"
PROJECT = Path("/workspace/scratch/c7d3a459ceaa/lean-project")
RUNTIME = Path("/workspace/scratch/993f2fea07fd/lean-env")
LEAN = RUNTIME / "lean-4.33.1-linux/bin/lean"
LOCK = PROJECT / ".runtime/research-compile.lock"
NAMES = ['W15PinAnnuli.perpendicular_pin_relation', 'W15PinAnnuli.relation_upper_bounds', 'W15PinAnnuli.fixed_point_le_max', 'W15PinAnnuli.one_third_deficit_le_fixed_point', 'W15PinAnnuli.deficit_pos', 'W15PinAnnuli.separated_window_contact', 'W15PinAnnuli.quarter_deficit_window_contact']
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def git_head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()

manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
paths = [RUNTIME / "lean-4.33.1-linux/lib/lean"]
paths.extend(RUNTIME / "formal-conjectures/.lake/packages" / package["name"] / ".lake/build/lib/lean"
             for package in manifest["packages"])
paths.append(PROJECT / ".lake/build/lib/lean")
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(map(str, paths))
env["LEAN_NUM_THREADS"] = "1"
env["TMPDIR"] = str(PROJECT / ".runtime/tmp")
source = SOURCE.read_bytes()
command = ["flock", "-x", str(LOCK), str(LEAN), "-j1", "--stdin"]
receipt = {
    "kind": "research_helper_elaboration_and_axiom_audit",
    "helper_only": True,
    "official_checker_run": False,
    "source_path": str(SOURCE),
    "source_sha256_before": hashlib.sha256(source).hexdigest(),
    "source_bytes": len(source),
    "command_argv": command,
    "stdin_source": str(SOURCE),
    "cwd": str(PROJECT),
    "environment": {k: env[k] for k in ["LEAN_PATH", "LEAN_NUM_THREADS", "TMPDIR"]},
    "lean_version": subprocess.check_output([str(LEAN), "--version"], text=True).strip(),
    "formal_conjectures_commit": git_head(PROJECT),
    "mathlib_commit": git_head(RUNTIME / "formal-conjectures/.lake/packages/mathlib"),
    "upstream_main_at_start": git_head(PROJECT.parent / "upstream"),
    "math_work_head_at_start": git_head(RUN),
    "forbidden_source_tokens": re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", source.decode()),
    "started_at": now(),
    "progress": [],
}
started = time.monotonic()
process = subprocess.Popen(command, cwd=PROJECT, env=env, stdin=subprocess.PIPE,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           start_new_session=True)
receipt["process_pid_in_command_namespace"] = process.pid
first = True
while True:
    try:
        stdout, stderr = process.communicate(input=source if first else None, timeout=20)
        code = process.returncode
        break
    except subprocess.TimeoutExpired:
        first = False
        progress = {"elapsed_seconds": round(time.monotonic() - started, 3),
                    "status": "waiting_for_lock_or_compiling"}
        receipt["progress"].append(progress)
        print(json.dumps(progress), flush=True)
        if time.monotonic() - started > 900:
            os.killpg(process.pid, signal.SIGKILL)
            stdout, stderr = process.communicate()
            code = 124
            receipt["timeout_seconds"] = 900
            break
stdout_text = stdout.decode(errors="replace")
stderr_text = stderr.decode(errors="replace")
(RECEIPTS / "pin-annuli.stdout.log").write_bytes(stdout)
(RECEIPTS / "pin-annuli.stderr.log").write_bytes(stderr)
axioms = {}
for name in NAMES:
    match = re.search(re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]", stdout_text)
    if match:
        axioms[name] = [a.strip() for a in match.group(1).split(",") if a.strip()]
    elif "'" + name + "' does not depend on any axioms" in stdout_text:
        axioms[name] = []
receipt.update({
    "completed_at": now(),
    "elapsed_seconds": time.monotonic() - started,
    "exit_code": code,
    "source_sha256_after": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "stdout_sha256": hashlib.sha256(stdout).hexdigest(),
    "stderr_sha256": hashlib.sha256(stderr).hexdigest(),
    "stdout_file": "pin-annuli.stdout.log",
    "stderr_file": "pin-annuli.stderr.log",
    "axioms": axioms,
    "axiom_audit_passed": len(axioms) == len(NAMES) and all(set(a) <= ALLOWED for a in axioms.values()),
    "math_work_head_at_finish": git_head(RUN),
})
receipt["passed"] = (code == 0 and receipt["axiom_audit_passed"]
                     and not receipt["forbidden_source_tokens"]
                     and receipt["source_sha256_before"] == receipt["source_sha256_after"])
(RECEIPTS / "pin-annuli.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"exit_code": code, "elapsed_seconds": receipt["elapsed_seconds"],
                  "passed": receipt["passed"], "axioms": axioms,
                  "stdout": stdout_text, "stderr": stderr_text}), flush=True)
sys.exit(0 if receipt["passed"] else (code or 1))
