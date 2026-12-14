#!/usr/bin/env python3
"""Capture one real verification command under the inherited finite budget."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time


def digest(path):
    b = Path(path).read_bytes()
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}


def rss_bytes(pid):
    try:
        status = Path(f"/proc/{pid}/status").read_text()
        own = next((int(line.split()[1]) * 1024 for line in status.splitlines()
                    if line.startswith("VmRSS:")), 0)
        children = Path(f"/proc/{pid}/task/{pid}/children").read_text().split()
        return own + sum(rss_bytes(int(child)) for child in children)
    except (FileNotFoundError, ProcessLookupError):
        return 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--name", required=True)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cwd", required=True, type=Path)
    parser.add_argument("--input", action="append", default=[])
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        parser.error("missing command")
    args.out.mkdir(parents=True, exist_ok=True)
    paths = {suffix: args.out / f"{args.name}.{suffix}" for suffix in ("stdout", "stderr", "json")}
    if any(path.exists() for path in paths.values()):
        raise RuntimeError("Refusing to overwrite an earlier command receipt")
    inputs = {str(Path(path).resolve()): digest(path) for path in args.input}
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    clock = time.monotonic()
    timed_out = memory_limit_hit = output_limit_hit = False
    peak = 0
    def enforce_process_limits():
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_CPU, (300, 301))

    command_env = os.environ.copy()
    command_env.update(LEAN_NUM_THREADS="1", LEAN_IMPORT_WORKERS="1")

    with paths["stdout"].open("wb") as stdout, paths["stderr"].open("wb") as stderr:
        proc = subprocess.Popen(command, cwd=args.cwd, stdout=stdout, stderr=stderr,
                                start_new_session=True, preexec_fn=enforce_process_limits,
                                env=command_env)
        while proc.poll() is None:
            peak = max(peak, rss_bytes(proc.pid))
            timed_out = time.monotonic() - clock > 300
            memory_limit_hit = peak > 3500 * 1024 * 1024
            output_limit_hit = sum(paths[k].stat().st_size for k in ("stdout", "stderr")) > 32 * 1024 * 1024
            if timed_out or memory_limit_hit or output_limit_hit:
                os.killpg(proc.pid, signal.SIGKILL)
                break
            time.sleep(0.05)
        code = proc.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    actual_peak = usage.ru_maxrss * 1024
    memory_limit_hit = memory_limit_hit or actual_peak > 3500 * 1024 * 1024
    receipt = {
        "session_id": "sess-20261214-0600-9a73", "name": args.name,
        "claim_commit": "fc7c7b9363f64bda86d0a2c7dda67f3f5114e437",
        "argv": command, "cwd": str(args.cwd.resolve()), "started_utc": started,
        "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "elapsed_seconds": time.monotonic() - clock, "exit_code": code,
        "max_sampled_rss_bytes": peak, "timed_out": timed_out,
        "proc_rss_sampling_available": peak > 0,
        "max_rusage_rss_bytes": actual_peak,
        "address_space_limit_bytes": None,
        "rss_acceptance_checked_after_exit": True,
        "verification_environment": {k: command_env[k] for k in ("LEAN_NUM_THREADS", "LEAN_IMPORT_WORKERS", "LEAN_PATH") if k in command_env},
        "memory_limit_hit": memory_limit_hit, "output_limit_hit": output_limit_hit,
        "limits": {"seconds": 300, "rss_mib": 3500, "output_mib": 32, "sample_seconds": 0.05},
        "source_before": inputs,
        "source_after": {str(Path(path).resolve()): digest(path) for path in args.input},
        "runner": digest(__file__),
        "stdout": {"path": paths["stdout"].name, **digest(paths["stdout"])},
        "stderr": {"path": paths["stderr"].name, **digest(paths["stderr"])},
        "whole_H3_proved": False, "stock_verdict": None,
    }
    paths["json"].write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: receipt[k] for k in ("name", "exit_code", "elapsed_seconds", "max_rusage_rss_bytes", "timed_out", "memory_limit_hit")}))
    return 0 if code == 0 and inputs == receipt["source_after"] and not any((timed_out, memory_limit_hit, output_limit_hit)) else 1


if __name__ == "__main__":
    raise SystemExit(main())
