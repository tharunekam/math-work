#!/usr/bin/env python3
"""Compile explicitly named development modules; retain exact source/command receipts."""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument("modules", nargs="+")
p.add_argument("--memory", type=int, default=6144)
p.add_argument("--timeout", type=int, default=1000)
a = p.parse_args()
here = Path(__file__).resolve().parent
workspace = next(q for q in here.parents if (q / "lean-env/environment.sh").is_file())
build = workspace / "audit/seven-sharp-build"
build.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(map(str, [build, here,
    workspace / "audit/fermat-composite-build",
    workspace / "lean-env/w43-bridge/build"])) + ":" + env.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
for module in a.modules:
    lock = (build / (module + ".compile.lock")).open("a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    source = here / (module + ".lean")
    data = source.read_bytes()
    command = ["lean", "-j1", f"-M{a.memory}", "-DwarningAsError=true",
               "-Dweak.linter.style.moduleDocstring=false", "-o", str(build / (module + ".olean")), str(source)]
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    start = time.monotonic()
    logs = here / "compile_logs"
    logs.mkdir(exist_ok=True)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    outpath, errpath = (logs / (module + "." + stamp + suffix) for suffix in [".stdout.txt", ".stderr.txt"])
    inflight = here / (module + ".inflight.json")
    running = {"status": "RUNNING_NO_RESULT", "started_at": started, "command": command,
               "source_sha256": hashlib.sha256(data).hexdigest(), "stdout_file": str(outpath),
               "stderr_file": str(errpath), "driver_pid": os.getpid()}
    inflight.write_text(json.dumps(running, indent=2) + "\n")
    print(json.dumps({"module": module, "status": "STARTED", "started_at": started}), flush=True)
    timed_out = False
    try:
        with outpath.open("w") as out, errpath.open("w") as err:
            run = subprocess.run(command, env=env, cwd=workspace, stdout=out, stderr=err,
                                 text=True, timeout=a.timeout)
        code = run.returncode
    except subprocess.TimeoutExpired:
        code = 124
        timed_out = True
    stdout, stderr = outpath.read_text(errors="replace"), errpath.read_text(errors="replace")
    record = {"schema_version": 1, "module": module,
        "scope": "Development helper compilation; not the exact-target official checker",
        "started_at": started, "elapsed_seconds": round(time.monotonic() - start, 3),
        "source_sha256": hashlib.sha256(data).hexdigest(), "source_bytes": len(data),
        "lean_version": version, "command": command, "cwd": str(workspace),
        "lean_path": env["LEAN_PATH"], "exit_code": code,
        "stdout": stdout, "stderr": stderr, "timed_out": timed_out,
        "stdout_file": str(outpath), "stderr_file": str(errpath),
        "peak_children_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "dependencies": {"upstream_base": "63f27075cfded77d0dadcdac59b3e8782c48f667",
            "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474"}}
    receipt = here / (module + ".compile.receipt.json")
    if receipt.exists():
        with (here / (module + ".compile.attempts.jsonl")).open("a") as prior:
            prior.write(json.dumps(json.loads(receipt.read_text())) + "\n")
    receipt.write_text(json.dumps(record, indent=2) + "\n")
    running.update(status="COMPLETE", exit_code=code, receipt=str(receipt))
    inflight.write_text(json.dumps(running, indent=2) + "\n")
    print(json.dumps({k: record[k] for k in ["module", "exit_code", "elapsed_seconds",
        "peak_children_rss_kib", "source_sha256", "stdout", "stderr"]}), flush=True)
    if code:
        raise SystemExit(code)
    fcntl.flock(lock, fcntl.LOCK_UN)
    lock.close()
