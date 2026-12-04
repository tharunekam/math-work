#!/usr/bin/env python3
"""Check the standalone concentration assembly with strict flags and seekable stdin."""
from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time

RUN = Path(__file__).resolve().parent.parent
SOURCE = RUN / "PinConcentration.lean"
RECEIPTS = RUN / "receipts"
PROJECT = Path("/workspace/scratch/c7d3a459ceaa/lean-project")
RUNTIME = Path("/workspace/scratch/993f2fea07fd/lean-env")
LEAN = RUNTIME / "lean-4.33.1-linux/bin/lean"
LOCK = PROJECT / ".runtime/research-compile.lock"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "pin-concentration.attempt-01"


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def git_head(path):
    return subprocess.check_output(
        ["git", "-C", str(path), "rev-parse", "HEAD"], text=True
    ).strip()


def interrupted(_signum, _frame):
    raise KeyboardInterrupt


def stop_child(process):
    """Stop only our isolated Lean process group, then reap it."""
    if process is None or process.poll() is not None:
        return
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()


signal.signal(signal.SIGTERM, interrupted)
manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
paths = [RUNTIME / "lean-4.33.1-linux/lib/lean"]
paths.extend(
    RUNTIME / "formal-conjectures/.lake/packages" / package["name"] / ".lake/build/lib/lean"
    for package in manifest["packages"]
)
paths.append(PROJECT / ".lake/build/lib/lean")
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(map(str, paths))
env["LEAN_NUM_THREADS"] = "1"
env["TMPDIR"] = str(PROJECT / ".runtime/tmp")
source = SOURCE.read_bytes()
names = json.loads((RUN / "pin-concentration-provenance.json").read_text())["public_theorem_inventory"]
payload = source + ("\n" + "\n".join("#print axioms " + name for name in names) + "\n").encode()
input_path = RECEIPTS / f"{PREFIX}.input.lean"
input_path.write_bytes(payload)
command = [str(LEAN), "-j1", "--stdin", "-DautoImplicit=false", "-DwarningAsError=true"]
receipt = {
    "kind": "research_helper_elaboration_and_axiom_audit",
    "helper_only": True,
    "official_checker_run": False,
    "source_path": str(SOURCE),
    "source_sha256_before": hashlib.sha256(source).hexdigest(),
    "source_bytes": len(source),
    "command_argv": command,
    "stdin_source": str(input_path),
    "stdin_sha256": hashlib.sha256(payload).hexdigest(),
    "stdin_delivery": "seekable temporary file with frozen source plus all 39 public theorem axiom queries",
    "cwd": str(PROJECT),
    "locking": {"kind": "parent_held_fcntl_flock", "path": str(LOCK)},
    "child_process_group": "isolated; terminated and reaped before lock release",
    "environment": {key: env[key] for key in ["LEAN_PATH", "LEAN_NUM_THREADS", "TMPDIR"]},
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
process = None
stdout = b""
stderr = b""
code = 1
with LOCK.open("a") as lock_handle:
    acquired = False
    last_report = started
    try:
        while not acquired:
            try:
                fcntl.flock(lock_handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                acquired = True
            except BlockingIOError:
                elapsed = time.monotonic() - started
                if elapsed > 60:
                    raise subprocess.TimeoutExpired(command, 60)
                if time.monotonic() - last_report >= 20:
                    progress = {"elapsed_seconds": round(elapsed, 3), "status": "waiting_for_lock"}
                    receipt["progress"].append(progress)
                    print(json.dumps(progress), flush=True)
                    last_report = time.monotonic()
                time.sleep(0.2)
        receipt["lock_acquired_at"] = now()
        compile_started = time.monotonic()
        receipt["lock_wait_seconds"] = time.monotonic() - started
        print(json.dumps({"status": "lock_acquired", "wait_seconds": receipt["lock_wait_seconds"]}), flush=True)
        with tempfile.TemporaryFile(mode="w+b") as source_input:
            source_input.write(payload)
            source_input.seek(0)
            process = subprocess.Popen(
                command, cwd=PROJECT, env=env, stdin=source_input,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True,
                close_fds=True,
            )
        receipt["process_pid_in_command_namespace"] = process.pid
        while True:
            try:
                stdout, stderr = process.communicate(timeout=20)
                code = process.returncode
                break
            except subprocess.TimeoutExpired:
                elapsed = time.monotonic() - started
                progress = {"elapsed_seconds": round(elapsed, 3), "status": "compiling"}
                receipt["progress"].append(progress)
                print(json.dumps(progress), flush=True)
                if time.monotonic() - compile_started > 240:
                    raise
    except subprocess.TimeoutExpired:
        stop_child(process)
        if process is not None:
            stdout, stderr = process.communicate()
        code = 124
        receipt["timeout_seconds"] = 240 if acquired else 60
    except KeyboardInterrupt:
        stop_child(process)
        if process is not None:
            stdout, stderr = process.communicate()
        code = 130
        receipt["interrupted"] = True
    finally:
        stop_child(process)
        if acquired:
            fcntl.flock(lock_handle, fcntl.LOCK_UN)
            receipt["lock_released_at"] = now()

stdout_text = stdout.decode(errors="replace")
stderr_text = stderr.decode(errors="replace")
(RECEIPTS / f"{PREFIX}.stdout.log").write_bytes(stdout)
(RECEIPTS / f"{PREFIX}.stderr.log").write_bytes(stderr)
axioms = {}
for name in names:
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
    "stdout_file": f"{PREFIX}.stdout.log",
    "stderr_file": f"{PREFIX}.stderr.log",
    "axioms": axioms,
    "warnings": [line for line in stdout_text.splitlines() if "warning:" in line],
    "axiom_audit_passed": len(axioms) == len(names) and bool(names)
        and all(set(a) <= ALLOWED for a in axioms.values()),
    "math_work_head_at_finish": git_head(RUN),
})
receipt["passed"] = (
    code == 0 and receipt["axiom_audit_passed"]
    and not receipt["forbidden_source_tokens"] and not receipt["warnings"]
    and receipt["source_sha256_before"] == receipt["source_sha256_after"]
)
(RECEIPTS / f"{PREFIX}.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({
    "exit_code": code, "elapsed_seconds": receipt["elapsed_seconds"],
    "passed": receipt["passed"], "axioms": axioms,
    "stdout": stdout_text, "stderr": stderr_text,
}), flush=True)
sys.exit(0 if receipt["passed"] else (code if code > 0 else 1))
