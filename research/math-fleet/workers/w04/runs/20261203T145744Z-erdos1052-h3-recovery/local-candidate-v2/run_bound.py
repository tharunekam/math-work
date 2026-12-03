#!/usr/bin/env python3
"""Run the stock checker with external traces and exact Git-input binding."""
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
expected_head = sys.argv[5]
manifest_file = Path(__file__).with_name("inputs.json")
manifest_data = manifest_file.read_bytes()
assert hashlib.sha256(manifest_data).hexdigest() == "f947f018ceee1d5fec9e302e8a4515376319ea640699b56106f03b39e6261e67"
pinned = json.loads(manifest_data)
assert expected_head == pinned["head_sha"], "head differs from frozen attributed candidate commit"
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
def execution_snapshot():
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=checker)
    assert Path(git("rev-parse", "--show-toplevel").decode().strip()).resolve() == checker, "checker is not the Git worktree root"
    detached = subprocess.run(["git", "symbolic-ref", "-q", "HEAD"], cwd=checker, capture_output=True)
    assert detached.returncode == 1, "execution checkout must have detached HEAD"
    head = git("rev-parse", "HEAD").decode().strip()
    assert head == expected_head, "actual execution HEAD differs from prepared commit"
    assert subprocess.run(["git", "diff-index", "--cached", "--quiet", "HEAD", "--"], cwd=checker).returncode == 0, "index differs from HEAD"
    paths = ["tools", "data", source] + [entry["path"] for entry in pinned["files"]
                                        if entry["path"].startswith(("reductions/", "statements/"))]
    entries = git("ls-tree", "-r", "-z", "HEAD", "--", *paths).split(b"\0")
    files = []
    for entry in entries:
        if not entry:
            continue
        info, name = entry.split(b"\t", 1)
        mode, typ, blob = info.decode().split()
        assert typ == "blob" and mode in ("100644", "100755")
        path = name.decode()
        actual = checker / path
        assert actual.is_file() and not actual.is_symlink(), "checker input is not a regular file: " + path
        raw = actual.read_bytes()
        got_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        got_mode = "100755" if actual.stat().st_mode & 0o111 else "100644"
        assert got_blob == blob and got_mode == mode, "tracked checker input differs from HEAD: " + path
        files.append({"path": path, "mode": mode, "git_blob": blob, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()})
    assert len(files) == len(pinned["files"]), "input count differs from the candidate commit tree enumeration"
    actual_paths = set()
    for directory in ("tools", "data", "statements", "reductions", "proofs"):
        for actual in (checker / directory).rglob("*"):
            assert not actual.is_symlink(), "unexpected source-directory symlink"
            if actual.is_file():
                actual_paths.add(str(actual.relative_to(checker)))
    assert actual_paths == {f["path"] for f in files}, "extra or missing physical checker inputs"
    files.sort(key=lambda f: f["path"])
    # Partial-clone ancestry can be absent; a commit's own headers authenticate its parents.
    headers = git("cat-file", "commit", "HEAD").split(b"\n\n", 1)[0].splitlines()
    parents = [line[7:].decode("ascii") for line in headers if line.startswith(b"parent ")]
    current = {"head_sha": head, "tree_sha": git("rev-parse", "HEAD^{tree}").decode().strip(),
               "parents": parents, "files": files}
    assert current == pinned, "materialized inputs, root tree or raw parents differ from pinned manifest"
    return current

before = execution_snapshot()
if sys.argv[6:] == ["--preflight-only"]:
    print(json.dumps({"mode": "source preflight only", "head": before["head_sha"], "input_count": len(before["files"]), "stock_checker_launched": False}))
    sys.exit(0)
assert len(sys.argv) == 6, "unknown wrapper arguments"
before_path = checker / (tag + "-inputs-before.json")
before_path.write_text(json.dumps(before, indent=2) + "\n")
metadata = {"schema_version": 1, "started_at": utc(), "command": command,
            "cwd": str(checker), "proof_sha256_before": expected,
            "proof_bytes": candidate.stat().st_size,
            "checker_sha256": digest(checker / "tools/check.sh"),
            "native_checker_limits_unchanged": True,
            "external_timeout": None, "status": "running",
            "wrapper_sha256": digest(Path(__file__)), "progress_file": progress_path.name,
            "bash_trace_file": trace_path.name, "checker_source_unchanged": True,
            "instrumentation": "Bash xtrace goes to a separate inherited descriptor; checker, Lean arguments and deadlines are unchanged."}
metadata.update(executed_git_head_before=before["head_sha"], execution_tree_sha=before["tree_sha"],
                execution_parents=before["parents"], execution_kind="actual detached Git checkout",
                inputs_before_file=before_path.name, inputs_before_sha256=digest(before_path),
                checked_input_count=len(before["files"]))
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
                "rss_kib": int(fields[21]) * os.sysconf("SC_PAGE_SIZE") // 1024, "threads": int(fields[17])}
        except (OSError, ValueError, IndexError):
            continue
    owned = {root_pid}
    while True:
        new = owned | {pid for pid, row in rows.items() if row["ppid"] in owned}
        if new == owned:
            break
        owned = new
    selected = [row for pid, row in rows.items() if pid in owned]
    return {"process_count": len(selected), "thread_count_sum": sum(r["threads"] for r in selected), "rss_sum_kib": sum(r["rss_kib"] for r in selected),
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
    binding_ok = False
    try:
        after = execution_snapshot()
        after_path = checker / (tag + "-inputs-after.json")
        after_path.write_text(json.dumps(after, indent=2) + "\n")
        binding_ok = before == after
        metadata.update(executed_git_head_after=after["head_sha"], inputs_after_file=after_path.name,
                        inputs_after_sha256=digest(after_path), execution_inputs_unchanged=binding_ok)
    except Exception as error:
        metadata.update(execution_binding_error=str(error), execution_inputs_unchanged=False)
    metadata["wrapper_exit_code"] = code if binding_ok else 3
    receipt_path.write_text(json.dumps(metadata, indent=2) + "\n")
    record_event({"event": "finished", **metadata})
    sys.exit(metadata["wrapper_exit_code"])
