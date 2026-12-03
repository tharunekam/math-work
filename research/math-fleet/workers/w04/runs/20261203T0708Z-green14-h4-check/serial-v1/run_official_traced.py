#!/usr/bin/env python3
"""Run the unchanged official checker with an external Bash execution trace."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import re
import subprocess
import sys
import time

checker = Path(sys.argv[1]).resolve()
source = sys.argv[2]
tag = sys.argv[3]
expected = sys.argv[4]
candidate = checker / source
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(candidate) == expected, "candidate changed before check"
receipt_path = checker / (tag + "-run.json")
verdict_path = checker / (tag + "-verdict.json")
time_path = checker / (tag + "-time.txt")
log_path = checker / (tag + "-output.log")
progress_path = checker / (tag + "-progress.jsonl")
trace_path = checker / (tag + "-bash-trace.log")
assert not receipt_path.exists() and not verdict_path.exists(), "run tag already used"
utc = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
command = ["bash", "-x", "tools/check.sh", source, str(verdict_path)]
if Path("/usr/bin/time").exists():
    command = ["/usr/bin/time", "-v", "-o", str(time_path)] + command
metadata = {"schema_version": 1, "started_at": utc(), "command": command,
            "cwd": str(checker), "proof_sha256_before": expected,
            "proof_bytes": candidate.stat().st_size,
            "checker_sha256": digest(checker / "tools/check.sh"),
            "native_checker_limits_unchanged": True,
            "external_timeout": None, "status": "running",
            "wrapper_sha256": digest(Path(__file__)), "progress_file": progress_path.name,
            "bash_trace_file": trace_path.name, "checker_source_unchanged": True,
            "instrumentation": "Bash xtrace goes to a separate inherited descriptor; checker, Lean arguments and deadlines are unchanged."}
receipt_path.write_text(json.dumps(metadata, indent=2) + "\n")
started = time.monotonic()

def record_event(event):
    line = json.dumps(event)
    with progress_path.open("a") as stream:
        stream.write(line + "\n")
        stream.flush()
    print(line, flush=True)

def process_snapshot(root_pid):
    rows = {}
    for p in Path("/proc").iterdir():
        if not p.name.isdigit():
            continue
        try:
            fields = (p / "stat").read_text().rsplit(")", 1)[1].split()
            rows[int(p.name)] = {"pid": int(p.name), "ppid": int(fields[1]),
                "cpu_ticks": int(fields[11]) + int(fields[12]),
                "rss_kib": int(fields[21]) * os.sysconf("SC_PAGE_SIZE") // 1024}
        except (OSError, ValueError, IndexError):
            continue
    owned = {root_pid}
    while True:
        new = owned | {pid for pid, row in rows.items() if row["ppid"] in owned}
        if new == owned:
            break
        owned = new
    selected = [row for pid, row in rows.items() if pid in owned]
    return {"process_count": len(selected), "rss_sum_kib": sum(r["rss_kib"] for r in selected),
            "cpu_seconds": sum(r["cpu_ticks"] for r in selected) / os.sysconf("SC_CLK_TCK")}

with log_path.open("wb") as log, trace_path.open("wb") as trace:
    child_env = os.environ.copy()
    child_env["BASH_XTRACEFD"] = str(trace.fileno())
    child_env["PS4"] = "+ "
    try:
        proc = subprocess.Popen(command, cwd=checker, stdout=log, stderr=subprocess.STDOUT,
                                env=child_env, pass_fds=(trace.fileno(),))
    except OSError as error:
        metadata.update(status="wrapper_launch_failure", finished_at=utc(), error=str(error), candidate_started=False)
        receipt_path.write_text(json.dumps(metadata, indent=2) + "\n")
        raise
    record_event({"event": "started", "at": metadata["started_at"], "proof_sha256": expected})
    while True:
        try:
            code = proc.wait(timeout=30)
            break
        except subprocess.TimeoutExpired:
            fc = Path(os.environ["OMA_FC"])
            progress = {"event": "progress", "at": utc(), "elapsed_seconds": round(time.monotonic()-started, 1),
                        "submission_started": any(fc.glob("OMASubmission_*.lean")),
                        "compiled_reduction_count": len(list((fc / ".lake/build/lib/lean/OMAReductions").glob("*.olean"))),
                        **process_snapshot(proc.pid)}
            metadata.update(last_progress=progress,
                            submission_started=metadata.get("submission_started", False) or progress["submission_started"])
            receipt_path.write_text(json.dumps(metadata, indent=2) + "\n")
            record_event(progress)
    metadata.update(status="finished", finished_at=utc(), exit_code=code,
                    elapsed_seconds=round(time.monotonic()-started, 3),
                    proof_sha256_after=digest(candidate), source_unchanged=digest(candidate) == expected,
                    verdict_file=verdict_path.name, verdict_sha256=digest(verdict_path) if verdict_path.exists() else None,
                    timing_file=time_path.name if time_path.exists() else None, output_file=log_path.name,
                    waited_children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    trace.flush()
    trace_text = trace_path.read_text(errors="replace")
    compiler_codes = re.findall(r"^\+ RC=(-?\d+)$", trace_text, re.MULTILINE)
    metadata.update(bash_trace_sha256=digest(trace_path),
                    candidate_compiler_exit_code=int(compiler_codes[-1]) if compiler_codes else None)
    if verdict_path.exists():
        verdict = json.loads(verdict_path.read_text())
        metadata.update(verdict=verdict.get("verdict"), reason=verdict.get("reason"))
    receipt_path.write_text(json.dumps(metadata, indent=2) + "\n")
    record_event({"event": "finished", **metadata})
    sys.exit(code)
