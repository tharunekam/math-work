#!/usr/bin/env python3
"""Pinned hosted canonical verification for original E1052 rows 643 and 646."""
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import traceback
from datetime import datetime, timezone

SESSION = "sess-20261214-0603-7a76"
CONTROL = Path(__file__).resolve().parent
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
WORK = ROOT / "ci-work"
ARCHIVE_COMMIT = "2720d3065a95c307b12881611da3eccd16d95012"
ARCHIVE_PATH = "verification/erdos1052/session-7a76/row607/row607-run001-complete.tar.gz"
ARCHIVE_SHA = "5a249ede818ef2a1c4feb7f78a6ba1dfab5ca094635aa3c8439c6f5d2701327f"
RUNTIME_SHA = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
RUNNER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
RELEASE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RELEASE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ROWS = [
    (643, "084e604b6df703548e387a6c533425f8db8548c4", "07d9e162536e8b80b835454a292d3a017e73da66c76572f863a512ae490921b9", 26, 43, 55),
    (646, "82f1d13c0e815937f1a7f3d7308b62d40ec010a6", "8acc0f38ddb0a742920f2085cc439a9c87c1dc9c2fa534559bc2703c230bd6ad", 29, 45, 61),
]
ENV = {key: os.environ[key] for key in ("PATH", "LANG", "LC_ALL", "TMPDIR") if key in os.environ}
EVENTS = []
GIT_OBJECTS = []

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def utc():
    return datetime.now(timezone.utc).isoformat()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def file_sha(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            value.update(block)
    return value.hexdigest()

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def safe_relative(text):
    path = PurePosixPath(text)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == text and "\\" not in text, "Unsafe path")
    return Path(*path.parts)

def log_command(label, argv, cwd, timeout=900):
    index = len(EVENTS)
    out = WORK / "setup-logs" / (f"{index:03d}-" + label + ".stdout")
    err = out.with_suffix(".stderr")
    started = time.monotonic()
    event = {"label": label, "argv": argv, "cwd": str(cwd), "started_utc": utc(), "timeout_seconds": timeout}
    EVENTS.append(event)
    try:
        with out.open("wb") as stdout, err.open("wb") as stderr:
            result = subprocess.run(argv, cwd=cwd, env=ENV, stdout=stdout, stderr=stderr, timeout=timeout, check=False)
        event["exit_code"] = result.returncode
        require(result.returncode == 0, "Setup command failed: " + label)
    except BaseException as exc:
        event["failure"] = type(exc).__name__ + ": " + str(exc)
        raise
    finally:
        event.update({"finished_utc": utc(), "elapsed_seconds": time.monotonic() - started})
        for name, path in (("stdout", out), ("stderr", err)):
            if path.exists():
                event[name] = {"path": str(path.relative_to(WORK)), "bytes": path.stat().st_size, "sha256": file_sha(path)}
        write_json(WORK / "bootstrap.json", {"commands": EVENTS, "git_objects": GIT_OBJECTS})

def git_bytes(checkout, commit, path):
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=checkout, env=ENV, capture_output=True, check=True).stdout.decode().strip()
    require(head == commit, "Checkout HEAD differs from immutable source commit")
    result = subprocess.run(["git", "show", commit + ":" + path], cwd=checkout, env=ENV, capture_output=True, check=False)
    require(result.returncode == 0 and not result.stderr, "Cannot read clean immutable Git source: " + path)
    data = result.stdout
    GIT_OBJECTS.append({"checkout": str(checkout), "commit": commit, "repository_path": path,
                       "bytes": len(data), "sha256": sha(data),
                       "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()})
    return data

def prepare_runtime():
    archive = git_bytes(ROOT / "bootstrap-inputs", ARCHIVE_COMMIT, ARCHIVE_PATH)
    require(sha(archive) == ARCHIVE_SHA, "Historical runtime/runner archive hash mismatch")
    members = {
        "evidence/run-001/runtime-manifest.json": ("runtime-manifest.json", RUNTIME_SHA),
        "evidence/run-001/verify.py": ("verify.py", RUNNER_SHA),
    }
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tf:
        for name, (destination, expected) in members.items():
            info = tf.getmember(name)
            require(info.isfile(), "Historical archive member is not an ordinary file")
            data = tf.extractfile(info).read()
            require(sha(data) == expected, "Historical archive member hash mismatch: " + name)
            (WORK / destination).write_bytes(data)
    runtime_manifest = json.loads((WORK / "runtime-manifest.json").read_text())
    require(runtime_manifest["release_sha256"] == RELEASE_SHA, "Runtime release pin differs")
    release = WORK / "lean-release.tar.zst"
    log_command("public-release-download",
                ["curl", "--disable", "--fail", "--location", "--retry", "2", "--connect-timeout", "30",
                 "--max-time", "900", "--output", str(release), RELEASE_URL], ROOT, 930)
    require(file_sha(release) == RELEASE_SHA, "Official Lean release archive digest mismatch")
    runtime = WORK / "lean-minimal"
    runtime.mkdir()
    expected = {entry["path"]: entry for entry in runtime_manifest["files"]}
    require(len(expected) == len(runtime_manifest["files"]), "Duplicate runtime entry")
    found = set()
    stderr_path = WORK / "setup-logs" / "release-extraction.stderr"
    with stderr_path.open("wb") as stderr:
        process = subprocess.Popen(["zstd", "-dc", str(release)], env=ENV, stdout=subprocess.PIPE, stderr=stderr)
        try:
            with tarfile.open(fileobj=process.stdout, mode="r|") as tf:
                for info in tf:
                    prefix = "lean-4.33.1-linux/"
                    if not info.name.startswith(prefix):
                        continue
                    relative = info.name[len(prefix):]
                    if relative not in expected:
                        continue
                    require(relative not in found, "Duplicate selected release member")
                    found.add(relative)
                    entry = expected[relative]
                    target = runtime / safe_relative(relative)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    if entry["kind"] == "symlink":
                        require(info.issym() and info.linkname == entry["target"], "Runtime symlink differs")
                        target.symlink_to(entry["target"])
                    else:
                        require(info.isfile() and info.size == entry["bytes"], "Runtime member type/size differs")
                        with tf.extractfile(info) as src, target.open("wb") as dst:
                            shutil.copyfileobj(src, dst, 1048576)
                        require(file_sha(target) == entry["sha256"], "Extracted runtime member differs")
                        target.chmod(info.mode & 0o777)
            while process.stdout.read(1048576):
                pass
            require(process.wait(timeout=60) == 0, "Release decompressor failed")
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()
    require(found == set(expected), "Missing pinned runtime files")
    require(not stderr_path.read_bytes(), "Release extraction emitted stderr")
    (runtime / "runtime-manifest.json").write_bytes((WORK / "runtime-manifest.json").read_bytes())
    spec = importlib.util.spec_from_file_location("unchanged_verifier", WORK / "verify.py")
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    verification = verifier.check_runtime(runtime, runtime_manifest)
    release.unlink()
    return runtime, verifier, verification

def materialize(row, commit, manifest_sha, modules, targets):
    manifest_path = CONTROL / f"source-manifest-{row}.json"
    raw = manifest_path.read_bytes()
    require(sha(raw) == manifest_sha, "Control source manifest changed")
    manifest = json.loads(raw)
    require(manifest["source_commit"] == commit and len(manifest["sources"]) == modules and len(manifest["axiom_targets"]) == targets, "Wrong source closure")
    destination = WORK / f"inputs-{row}"
    destination.mkdir()
    checkout = ROOT / f"input{row}"
    for entry in manifest["sources"] + manifest["inputs"]:
        object_commit = entry.get("snapshot_commit", entry["source_commit"])
        object_path = entry.get("snapshot_repository_path", entry["repository_path"])
        require(object_commit == commit and entry.get("repository", "tharunekam/math-work") == "tharunekam/math-work", "Unexpected source repository/commit")
        data = git_bytes(checkout, object_commit, object_path)
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(len(data) == entry["bytes"] and sha(data) == entry["sha256"] and blob == entry["git_blob"], "Source-object binding mismatch")
        output = destination / safe_relative(entry["path"])
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(data)
    (WORK / f"source-manifest-{row}.json").write_bytes(raw)
    return destination

def descendants(seeds):
    """Capture descendants across process groups before terminating the verifier."""
    parents = {}
    for item in Path("/proc").iterdir():
        if not item.name.isdigit():
            continue
        try:
            stat = (item / "stat").read_text()
            tail = stat[stat.rindex(")") + 2:].split()
            parents.setdefault(int(tail[1]), []).append(int(item.name))
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    found = set(seeds)
    pending = list(seeds)
    while pending:
        for child in parents.get(pending.pop(), []):
            if child not in found:
                found.add(child)
                pending.append(child)
    return found

def terminate_tree(process, observed):
    observed = descendants(set(observed) | {process.pid})
    groups = set()
    for pid in observed:
        try:
            groups.add(os.getpgid(pid))
        except ProcessLookupError:
            pass
    # Recorder starts each Lean command in a separate session. Its group is
    # explicitly captured and terminated as well as the verifier's group.
    groups.discard(os.getpgrp())
    for group in groups:
        try:
            os.killpg(group, signal.SIGTERM)
        except ProcessLookupError:
            pass
    try:
        process.wait(timeout=20)
    except subprocess.TimeoutExpired:
        pass
    observed = descendants(observed)
    for pid in observed:
        try:
            group = os.getpgid(pid)
            if group != os.getpgrp():
                groups.add(group)
        except ProcessLookupError:
            pass
    for group in groups:
        try:
            os.killpg(group, signal.SIGKILL)
        except ProcessLookupError:
            pass
    process.wait(timeout=20)
    stopped_deadline = time.monotonic() + 20
    while True:
        running = []
        for pid in observed:
            try:
                stat = Path(f"/proc/{pid}/stat").read_text()
                if stat[stat.rindex(")") + 2:].split()[0] != "Z":
                    running.append(pid)
            except (FileNotFoundError, ProcessLookupError):
                pass
        if not running or time.monotonic() >= stopped_deadline:
            break
        time.sleep(0.10)
    return {"captured_pids": sorted(observed), "terminated_process_groups": sorted(groups),
            "running_survivors": running}

def run_row(spec, runtime):
    row, commit, manifest_sha, modules, targets, commands = spec
    result = {"row": row, "source_commit": commit, "source_manifest_sha256": manifest_sha, "status": "failed", "started_utc": utc()}
    process = None
    observed = set()
    try:
        inputs = materialize(row, commit, manifest_sha, modules, targets)
        evidence = WORK / "evidence" / f"row{row}"
        argv = [sys.executable, "-I", "-u", str(WORK / "verify.py"), "--source-root", str(inputs),
                "--manifest", str(WORK / f"source-manifest-{row}.json"), "--manifest-sha256", manifest_sha,
                "--toolchain", str(runtime), "--runtime-manifest", str(WORK / "runtime-manifest.json"),
                "--runtime-manifest-sha256", RUNTIME_SHA, "--output", str(evidence),
                "--memory-mib", "3500", "--compile-seconds", "300", "--kernel-seconds", "300"]
        result["argv"] = argv
        result["cwd"] = str(ROOT)
        result["outer_wall_seconds"] = 7200
        with (WORK / f"row{row}.stdout").open("wb") as stdout, (WORK / f"row{row}.stderr").open("wb") as stderr:
            process = subprocess.Popen(argv, cwd=ROOT, env=ENV, stdout=stdout, stderr=stderr, start_new_session=True)
            deadline = time.monotonic() + 7200
            while True:
                observed = descendants(observed | {process.pid})
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    result["outer_timeout"] = True
                    result["failure"] = "Outer 7200-second row budget exceeded; per-command 300-second limits were not raised."
                    result["descendant_cleanup"] = terminate_tree(process, observed)
                    result["exit_code"] = process.returncode
                    # A timeout is always failure, including a completion/timeout race.
                    raise RuntimeError(result["failure"])
                try:
                    code = process.wait(timeout=min(20, remaining))
                    break
                except subprocess.TimeoutExpired:
                    commands_path = evidence / "commands.json"
                    if commands_path.exists():
                        try:
                            current = json.loads(commands_path.read_text())
                            print("Row", row, "commands", len(current), "latest", current[-1]["label"], current[-1]["status"], flush=True)
                        except (ValueError, KeyError, IndexError):
                            pass
        result["exit_code"] = code
        receipt_path = evidence / "result.json"
        require(receipt_path.exists(), "No terminal canonical receipt")
        receipt = json.loads(receipt_path.read_text())
        result["canonical_receipt_sha256"] = file_sha(receipt_path)
        require(code == 0 and receipt["status"] == "passed" and receipt.get("finished_utc"), "Canonical verifier failed or incomplete")
        require(receipt["commands_total"] == receipt["commands_passed"] == commands and len(receipt["axiom_reports"]) == targets, "Incomplete canonical gate coverage")
        require(receipt["source_manifest_sha256"] == manifest_sha and receipt["runner_sha256"] == RUNNER_SHA and receipt["runtime_manifest_sha256"] == RUNTIME_SHA, "Canonical identities differ")
        require(receipt["stock_checker_verdict"] is None and receipt["upstream_publication"] is None, "Out-of-scope verdict")
        result["status"] = "passed"
    except BaseException as exc:
        result.setdefault("failure", type(exc).__name__ + ": " + str(exc))
        result["exception"] = type(exc).__name__ + ": " + str(exc)
        result["traceback"] = traceback.format_exc()
        if process is not None and "descendant_cleanup" not in result and (process.poll() is None or observed):
            result["descendant_cleanup"] = terminate_tree(process, observed)
            result["exit_code"] = process.returncode
        if result.get("descendant_cleanup", {}).get("running_survivors"):
            result["unsafe_to_continue"] = True
    finally:
        result["finished_utc"] = utc()
        write_json(WORK / f"row{row}-status.json", result)
    return result

def package(summary):
    write_json(WORK / "summary.json", summary)
    write_json(WORK / "bootstrap.json", {"commands": EVENTS, "git_objects": GIT_OBJECTS})
    publication = WORK / "publication"
    publication.mkdir()
    archive = publication / "complete-evidence.tar.gz"
    files = sorted(path for path in WORK.rglob("*") if path.is_file()
                   and path.relative_to(WORK).parts[0] not in {"publication", "lean-minimal", "__pycache__"}
                   and path.name != "lean-release.tar.zst")
    with archive.open("wb") as output, gzip.GzipFile(filename="", mode="wb", fileobj=output, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w|") as tf:
            for path in files:
                info = tf.gettarinfo(str(path), arcname=str(path.relative_to(WORK)))
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                info.mtime = 0
                with path.open("rb") as data:
                    tf.addfile(info, data)
    for path in files:
        relative = path.relative_to(WORK)
        if relative.parts[0].startswith("inputs-") or "project" in relative.parts:
            continue
        if path.suffix in {".pyc", ".olean", ".ir"}:
            continue
        destination = publication / "raw" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
    write_json(publication / "archive.json", {"bytes": archive.stat().st_size, "sha256": file_sha(archive),
        "files": len(files), "scope": "Full canonical receipts, raw logs, frozen source snapshots and generated objects; genuine runtime binaries are reproducible from the pinned official release, not bundled."})
    shutil.copyfile(WORK / "summary.json", publication / "summary.json")
    lines = [file_sha(path) + "  " + str(path.relative_to(publication)) + "\n" for path in sorted(publication.rglob("*")) if path.is_file()]
    (publication / "SHA256SUMS").write_text("".join(lines))

def main():
    WORK.mkdir()
    (WORK / "setup-logs").mkdir()
    (WORK / "controls").mkdir()
    for name in ("bootstrap.py", "publish.py", "request.json", "source-manifest-643.json", "source-manifest-646.json"):
        shutil.copyfile(CONTROL / name, WORK / "controls" / name)
    summary = {"session_id": SESSION, "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "workflow_commit": os.environ["GITHUB_SHA"], "status": "failed", "started_utc": utc(), "rows": [],
               "scope": "Exact original row643 and row646 theorem triples only. No whole-H3, stock-checker, or upstream merge verdict.",
               "resource_limits": {"per_command_seconds": 300, "memory_mib": 3500, "outer_row_seconds": 7200}}
    try:
        request = json.loads((CONTROL / "request.json").read_text())
        require(request == {"enabled": True, "request_id": "canonical-643-646-7a76-v1", "rows": [643, 646], "session_id": SESSION}, "Unexpected or disabled request")
        (WORK / "request.json").write_bytes((CONTROL / "request.json").read_bytes())
        runtime, _, runtime_receipt = prepare_runtime()
        summary["runtime_prepare"] = runtime_receipt
        for spec in ROWS:
            print("Starting canonical row", spec[0], flush=True)
            summary["rows"].append(run_row(spec, runtime))
            write_json(WORK / "summary.json", summary)
            print("Finished canonical row", spec[0], summary["rows"][-1]["status"], flush=True)
            if summary["rows"][-1].get("unsafe_to_continue"):
                raise RuntimeError("Owned child processes survived cleanup; refusing overlapping row execution")
        require(all(row["status"] == "passed" for row in summary["rows"]), "One or more canonical rows failed")
        summary["status"] = "passed"
    except BaseException as exc:
        summary["failure"] = type(exc).__name__ + ": " + str(exc)
        summary["traceback"] = traceback.format_exc()
    finally:
        summary["finished_utc"] = utc()
        package(summary)
    return 0 if summary["status"] == "passed" else 1

if __name__ == "__main__":
    sys.exit(main())
