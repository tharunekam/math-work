#!/usr/bin/env python3
"""Reconcile original E128 D2 receipts in a read-only hosted job.

This coordinator runs no Lean or kernel command and executes no archive code.
All executable readers and imported original controls are authenticated Git
bytes before use. Original object bodies remain the original native run's
attestation; this job does not independently rehash those omitted bodies.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import subprocess
import sys
import time
import traceback
import zipfile

sys.dont_write_bytecode = True
SESSION = "sess-20261214-0607-026b"
SCOPE = "d2_full_receipt_closeout_026b"
REPOSITORY = "tharunekam/math-work"
BRANCH = "swarm/problem-Erdos128.erdos_128"
CLAIM = "2de3d8d7b2eaa1249388c9ccea257d42fa765ad0"
BASE = "verification/erdos128/session-026b/d2-closeout"
CLAIM_PATH = BASE + "/claim.json"
WORKFLOW_PATH = ".github/workflows/erdos128-d2-receipt-closeout-session-026b.yml"
TEMPLATE_PATH = BASE + "/controls/prepared-workflow.yml"
CONTROL = "verification/erdos128/session-46fb/shards/full-d2"
PLAN_PATH = CONTROL + "/plans/full-d2.json"
ARCHIVE_COMMIT = "4cc6987098a87798c8092a539febecbe2004302e"
ARCHIVE_INDEX_PATH = CONTROL + "/receipts/49250059132-1/archive-index.json"
ACTIVATION = "557df7a130380f9fa441082580f8239fcf2c6bf9"
SOURCE = "f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c"
SOURCE_TREE = "f92fd0bb21e6f80529a1d83eb52ae81f64b833d5"
RUN, ATTEMPT, ORIGINAL_WORKFLOW = 49250059132, 1, 453243960
ROLES = [f"s{i:02d}" for i in range(24)]
BIND_KEYS = ("bytes", "sha256", "git_blob")
PLAN_PIN = {"bytes": 155601, "sha256": "ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4", "git_blob": "4d1334cabcf5a0a03205007ad3201ff4691a59c1"}
INDEX_PIN = {"bytes": 46816, "sha256": "1ca9e0633cb5b99ec876f1e52873a04663c4b9189ba69ae1891e2a103557e121", "git_blob": "68cbd5c2f7e76ab2b788febec060a116061acd61"}
INITIAL_CLAIM_PIN = {"bytes": 4810, "sha256": "b57939b0f1b06020053074f2120ad222b12827779310be4dc206d2c98f7695ee", "git_blob": "570cdba045179af342f5b05e4daef6d64c0703a0"}
SHARD_READER_PIN = {"bytes": 9539, "sha256": "fcb55466f692ab453399a4f57ca08eddbd7c86385f9818d12d8d77f6e61bb571", "git_blob": "0c0701aee264452fd47730e7698c1b79136daef2"}
COUNTS = {"shards": 24, "leaves": 1272, "strict_compile_kernel_pairs": 1676, "named_axiom_reports": 11010,
          "final_raw_proof_commands": 1472, "final_fresh_pairs": 44, "final_named_reports": 1314,
          "final_literal_contracts": 5, "final_imported_modules": 1286, "final_source_modules": 1329,
          "final_data_inputs": 7, "final_object_metadata_entries": 1330}
FINAL_STATUS = "AUTHENTICATED_ORIGINAL_D2_DONOR_ROWS_RECEIPTS_NO_NEW_OBJECT_BODY_REHASH"
COMPLETE_STATUS = "COMPLETE_ORIGINAL_D2_RECEIPT_AUDIT_NO_NEW_OBJECT_BODY_REHASH"
FAILED_STATUS = "FAILED_ORIGINAL_D2_RECEIPT_AUDIT"
HEX40, HEX64 = re.compile(r"[a-f0-9]{40}"), re.compile(r"[a-f0-9]{64}")
MAX_FINAL_MEMBERS, MAX_FINAL_FILE, MAX_FINAL_EXPANDED = 20000, 256000000, 512000000


def need(condition, message):
    if not condition:
        raise ValueError(message)


def utc():
    return datetime.now(timezone.utc).isoformat()


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)


def relative(name):
    need(isinstance(name, str) and name and not any(c in name for c in ("\\", ":", "\0", "\r", "\n")), "Invalid relative path")
    need(not name.startswith("/") and all(p not in ("", ".", "..") for p in name.split("/")), "Noncanonical relative path")
    return PurePosixPath(name)


def no_symlinks(path):
    path = Path(path).absolute()
    for part in (path, *path.parents):
        need(not part.is_symlink(), "Symlink in trusted path")
    return path


def regular(path):
    path = no_symlinks(path)
    need(stat.S_ISREG(path.stat().st_mode), "Expected regular file")
    return path


def within(root, name):
    root = no_symlinks(root)
    path = no_symlinks(root.joinpath(*relative(name).parts))
    need(path.resolve().is_relative_to(root.resolve()), "Path escapes root")
    return path


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def file_binding(path):
    path = regular(path)
    size = path.stat().st_size
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            count += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    need(count == size == path.stat().st_size, "File changed while hashing")
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}


def bound(row):
    need(isinstance(row, dict) and type(row.get("bytes")) is int and row["bytes"] >= 0 and
         isinstance(row.get("sha256"), str) and HEX64.fullmatch(row["sha256"]) is not None and
         isinstance(row.get("git_blob"), str) and HEX40.fullmatch(row["git_blob"]) is not None, "Invalid source binding")
    return {key: row[key] for key in BIND_KEYS}


def write_new(path, raw):
    path = no_symlinks(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(raw)


def json_new(path, data):
    write_new(path, (json.dumps(data, indent=2, sort_keys=True) + "\n").encode())


def read_json(path):
    return unique_json(regular(path).read_bytes())


def output_binding(root, path):
    path = regular(path)
    need(path.is_relative_to(root), "Output binding escapes output directory")
    return {"path": path.relative_to(root).as_posix(), **file_binding(path)}


def clean_environment(api=False):
    keys = ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "RUNNER_TEMP", "SSL_CERT_FILE", "SSL_CERT_DIR")
    env = {k: os.environ[k] for k in keys if k in os.environ}
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0")
    if api:
        token = os.environ.get("GH_TOKEN")
        need(bool(token), "Read-only GitHub API credential unavailable")
        env.update(GH_TOKEN=token, GH_HOST="github.com", GH_PROMPT_DISABLED="1", GH_PAGER="cat")
    return env


class Commands:
    def __init__(self, output):
        self.output, self.rows = output, []

    def run(self, argv, cwd, stdout, label, timeout=300, max_bytes=2000000, api=False):
        need(isinstance(argv, list) and all(isinstance(x, str) for x in argv), "Command must be an argv list")
        need(re.fullmatch(r"[a-zA-Z0-9_-]+", label) is not None, "Unsafe command label")
        number = len(self.rows)
        stderr = self.output / "operations" / f"{number:03d}-{label}.stderr"
        stdout, stderr = no_symlinks(stdout), no_symlinks(stderr)
        stdout.parent.mkdir(parents=True, exist_ok=True)
        stderr.parent.mkdir(parents=True, exist_ok=True)
        start, clock = utc(), time.monotonic()
        process, timed_out, overflow = None, False, False
        with stdout.open("xb") as out, stderr.open("xb") as err:
            process = subprocess.Popen(argv, cwd=str(cwd), env=clean_environment(api), stdout=out, stderr=err, start_new_session=True)
            while process.poll() is None:
                timed_out = time.monotonic() - clock > timeout
                overflow = stdout.stat().st_size > max_bytes or stderr.stat().st_size > 1048576
                if timed_out or overflow:
                    os.killpg(process.pid, signal.SIGKILL)
                    break
                time.sleep(0.05)
            exit_code = process.wait()
        overflow = overflow or stdout.stat().st_size > max_bytes or stderr.stat().st_size > 1048576
        record = {"number": number, "label": label, "argv": argv, "cwd": str(cwd),
                  "started_at_utc": start, "finished_at_utc": utc(), "elapsed_seconds": time.monotonic() - clock,
                  "timeout_seconds": timeout, "timed_out": timed_out, "output_limit_exceeded": overflow,
                  "exit_code": exit_code, "stderr": output_binding(self.output, stderr)}
        if stdout.is_relative_to(self.output):
            record["stdout"] = output_binding(self.output, stdout)
        else:
            record["stdout_external"] = {"path": str(stdout), **file_binding(stdout), "uploaded": False}
        self.rows.append(record)
        need(not timed_out and not overflow and exit_code == 0, "Read-only command failed: " + label)
        return stdout


def git_output(commands, repo, work, args, label, max_bytes=2000000, timeout=300):
    path = work / "git-output" / (str(len(commands.rows)) + "-" + label + ".txt")
    commands.run(["git", "-C", str(repo), *args], repo, path, label, timeout=timeout, max_bytes=max_bytes)
    return regular(path).read_bytes()


def git_text(commands, repo, work, args, label):
    return git_output(commands, repo, work, args, label).decode().strip()


def git_file(commands, repo, work, commit, path, pin, target, label):
    need(HEX40.fullmatch(commit) is not None, "Invalid immutable Git commit")
    relative(path)
    expected = bound(pin)
    object_id = git_text(commands, repo, work, ["rev-parse", commit + ":" + path], label + "-object")
    need(object_id == expected["git_blob"], "Git tree membership mismatch: " + label)
    commands.run(["git", "-C", str(repo), "show", commit + ":" + path], repo, target, label + "-bytes", max_bytes=expected["bytes"])
    need(file_binding(target) == expected, "Immutable Git bytes mismatch: " + label)
    return target


def validate_manifest(manifest):
    need(manifest.get("schema_version") == 1 and manifest.get("session_id") == SESSION and manifest.get("scope") == SCOPE and
         manifest.get("claim_commit") == CLAIM and manifest.get("repository") == REPOSITORY and manifest.get("branch") == BRANCH,
         "Source manifest identity mismatch")
    rows = manifest["source_files"]
    need(isinstance(rows, list) and len(rows) == 6, "Exactly six reviewed source roles required")
    roles = {row["role"]: row for row in rows}
    need(set(roles) == {"driver", "final_reader", "shard_reader", "outer_reader", "plan", "archive_index"}, "Source role coverage mismatch")
    need(len({row["path"] for row in rows}) == len(rows), "Duplicate source path")
    for row in rows:
        bound(row)
        need(str(relative(row["path"])).startswith(BASE + "/"), "Source file outside owned packet")
    need(bound(roles["plan"]) == PLAN_PIN and bound(roles["archive_index"]) == INDEX_PIN and
         bound(roles["shard_reader"]) == SHARD_READER_PIN, "Original source pins changed")
    need(manifest["original_plan"] == {"commit": ACTIVATION, "path": PLAN_PATH, **PLAN_PIN} and
         manifest["original_archive_index"] == {"commit": ARCHIVE_COMMIT, "path": ARCHIVE_INDEX_PATH, **INDEX_PIN},
         "Original plan/index provenance mismatch")
    need(manifest["ownership_claim"]["path"] == CLAIM_PATH, "Ownership source path mismatch")
    bound(manifest["ownership_claim"])
    return roles


def validate_claim(claim):
    need(claim.get("schema") == "e128-d2-successor-receipt-claim-v1" and claim.get("session_id") == SESSION and
         claim.get("scope") == SCOPE and claim.get("status") == "CLAIMED_RECEIPT_ENGINEERING" and claim.get("branch") == BRANCH,
         "Owned receipt scope is not currently claimed")
    need(claim.get("owned_paths") == [BASE + "/", WORKFLOW_PATH] and
         claim.get("permissions") == {"contents": "read", "actions": "read"} and
         claim.get("new_lean_or_kernel_job") is False and claim.get("source_and_original_parser_changes") is False,
         "Receipt-only ownership boundary changed")
    need(claim["original_run"]["id"] == RUN and claim["original_run"]["attempt"] == ATTEMPT and
         claim["original_run"]["activation"] == ACTIVATION and claim["original_receipts"]["commit"] == ARCHIVE_COMMIT,
         "Ownership original run/archive pins changed")


def latest_scope_record(ledger):
    # Read structurally attached status records only. Incidental prose is not ownership.
    token = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(SCOPE) + r"(?![A-Za-z0-9_])")
    status = r"(?:CLAIMED_RECEIPT_ENGINEERING|CLAIMED|OPEN|PROVED_RELEASED|PROVED|RELEASED|TRANSFERRED(?:_[A-Z_]+)?|DEAD_END|MERGED|SUBMITTED)"
    expression = re.compile(r"(?P<status>" + status + r")(?P<owner>\([^\n]*?\))?")
    found = []
    for number, raw in enumerate(ledger.splitlines(), 1):
        line = raw.strip().removeprefix("- ").replace("**", "").replace("`", "")
        if not token.search(line):
            continue
        attached = None
        before = re.match(r"^(?P<value>" + status + r"(?:\([^\n]*?\))?)\s*:\s*" + re.escape(SCOPE) + r"(?![A-Za-z0-9_])", line)
        after = re.match(r"^" + re.escape(SCOPE) + r"(?![A-Za-z0-9_])\s*(?:\||:|-)?\s*(?P<value>" + status + r"(?:\([^\n]*?\))?)", line)
        if before or after:
            attached = (before or after).group("value")
        elif line.startswith("|"):
            cells = [x.strip() for x in line.strip("|").split("|")]
            if cells and cells[0] == SCOPE and len(cells) >= 2 and expression.fullmatch(cells[1]):
                attached = cells[1]
        if attached is not None:
            match = expression.fullmatch(attached)
            need(match is not None, "Malformed explicit ownership status")
            owners = re.findall(r"sess-[A-Za-z0-9-]+", match.group("owner") or "")
            found.append({"line_number": number, "text": raw, "status": match.group("status"),
                          "owner": owners[0] if len(owners) == 1 else None})
    need(bool(found), "No explicit owned scope record")
    latest = found[-1]
    need(latest["status"] in {"CLAIMED", "CLAIMED_RECEIPT_ENGINEERING"} and latest["owner"] == SESSION,
         "Latest explicit ledger record does not authorize this session")
    return latest


def validate_metadata(run, jobs, artifacts, index):
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["workflow_id"] == ORIGINAL_WORKFLOW and
         run["head_sha"] == ACTIVATION and run["head_branch"] == BRANCH and run["event"] == "push" and
         run["repository"]["full_name"] == REPOSITORY and run["status"] == "completed" and run["conclusion"] == "success",
         "Original native run is not exact terminal success")
    need(run["path"].split("@")[0] == ".github/workflows/erdos128-d2-full-session-46fb.yml", "Original workflow path mismatch")
    need(jobs["total_count"] == len(jobs["jobs"]) == 26, "Original job pagination/coverage mismatch")
    jmap = {j["name"]: j for j in jobs["jobs"]}
    need(set(jmap) == {"assembly", "archive"} | {f"shards ({role})" for role in ROLES} and len({j["id"] for j in jobs["jobs"]}) == 26,
         "Original job names/IDs mismatch")
    for job in jobs["jobs"]:
        need(job["run_id"] == RUN and job["head_sha"] == ACTIVATION and job["status"] == "completed" and job["conclusion"] == "success",
             "Original job not successful")
    need(jmap["assembly"]["id"] == 151545443928 and jmap["archive"]["id"] == 151556251296, "Original final job IDs mismatch")
    need(artifacts["total_count"] == len(artifacts["artifacts"]) == 50, "Original artifact pagination/coverage mismatch")
    amap = {a["name"]: a for a in artifacts["artifacts"]}
    names = {f"e12846fulld2-{kind}-{role}-{RUN}-{ATTEMPT}" for kind in ("receipt", "objects") for role in ROLES}
    names |= {f"e12846fulld2-final-{kind}-{RUN}-{ATTEMPT}" for kind in ("receipt", "objects")}
    need(set(amap) == names and len({a["id"] for a in amap.values()}) == 50, "Original artifact roles/IDs mismatch")
    for artifact in amap.values():
        need(artifact["expired"] is False and artifact["workflow_run"]["id"] == RUN and
             artifact["workflow_run"]["head_sha"] == ACTIVATION and 0 < artifact["size_in_bytes"] < 100000000 and
             re.fullmatch(r"sha256:[a-f0-9]{64}", artifact["digest"]) is not None, "Unavailable or mismatched original artifact")
    rows = index["raw_artifacts"]
    need(len(rows) == 25 and sum(row["bytes"] for row in rows) == 254127728 and len({row["path"] for row in rows}) == 25,
         "Original durable ZIP count/size/path mismatch")
    need(index["identity"] == {"run_id": str(RUN), "run_attempt": str(ATTEMPT), "control_commit": ACTIVATION,
                               "workspace": "/home/runner/work/math-work/math-work"}, "Original archive index identity mismatch")
    by_role = {}
    for row in rows:
        bound(row)
        relative(row["path"])
        old = row["artifact"]
        actual = amap[old["name"]]
        for key in ("id", "name", "size_in_bytes", "digest"):
            need(old[key] == actual[key], "Original durable/current artifact identity mismatch")
        need(row["bytes"] == actual["size_in_bytes"] and "sha256:" + row["sha256"] == actual["digest"] and
             old["workflow_run"]["id"] == RUN and old["workflow_run"]["head_sha"] == ACTIVATION, "Durable ZIP/API binding mismatch")
        name = actual["name"]
        role = "final" if name == f"e12846fulld2-final-receipt-{RUN}-{ATTEMPT}" else name.split("-")[2]
        need(role in ROLES + ["final"] and role not in by_role and
             name == (f"e12846fulld2-final-receipt-{RUN}-{ATTEMPT}" if role == "final" else f"e12846fulld2-receipt-{role}-{RUN}-{ATTEMPT}"),
             "Durable receipt role mismatch")
        by_role[role] = (row, actual)
    need(set(by_role) == set(ROLES + ["final"]), "Incomplete25 original receipts")
    return by_role


def safe_final_extract(archive, destination):
    destination = no_symlinks(destination)
    need(not destination.exists(), "Final extraction target must be new")
    with zipfile.ZipFile(regular(archive)) as z:
        infos = z.infolist()
        need(0 < len(infos) <= MAX_FINAL_MEMBERS, "Final ZIP member limit")
        names, files, directories, total = set(), set(), set(), 0
        for info in infos:
            directory = info.is_dir()
            name = info.filename[:-1] if directory else info.filename
            relative(name)
            need(name not in names and not info.flag_bits & 1, "Duplicate/encrypted final ZIP entry")
            names.add(name)
            kind = stat.S_IFMT(info.external_attr >> 16)
            if directory:
                need(kind in (0, stat.S_IFDIR) and info.file_size == 0, "Invalid final ZIP directory")
                directories.add(name)
            else:
                need(kind in (0, stat.S_IFREG) and 0 <= info.file_size <= MAX_FINAL_FILE, "Special/oversized final ZIP entry")
                files.add(name)
                total += info.file_size
                need(total <= MAX_FINAL_EXPANDED, "Final ZIP expanded limit")
        for name in names:
            need(all(str(parent) not in files for parent in PurePosixPath(name).parents if str(parent) != "."), "Final ZIP file/directory prefix collision")
        # Complete CRC preflight precedes the first extraction write.
        for info in infos:
            count = 0
            with z.open(info) as source:
                for chunk in iter(lambda: source.read(1024 * 1024), b""):
                    count += len(chunk)
                    need(count <= info.file_size, "Final ZIP member exceeds declared size")
            need(count == info.file_size, "Final ZIP short member")
        destination.mkdir(parents=True)
        for info in infos:
            name = info.filename[:-1] if info.is_dir() else info.filename
            path = within(destination, name)
            if info.is_dir():
                path.mkdir(parents=True, exist_ok=True)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                with z.open(info) as source, path.open("xb") as output:
                    for chunk in iter(lambda: source.read(1024 * 1024), b""):
                        output.write(chunk)
                need(path.stat().st_size == info.file_size, "Final extraction size mismatch")
    return {"members": len(infos), "regular_files": len(files), "explicit_directories": len(directories),
            "expanded_bytes": total, "all_paths_preflighted_before_write": True, "all_member_crcs_checked_before_write": True}


def invoke_reader(output, role, argv, cwd, report, timeout):
    folder = output / "readers" / role
    folder.mkdir(parents=True, exist_ok=False)
    stdout, stderr = folder / "stdout.txt", folder / "stderr.txt"
    started, clock, timed_out, overflow = utc(), time.monotonic(), False, False
    exit_code, launch_error = None, None
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            process = subprocess.Popen(argv, cwd=str(cwd), env=clean_environment(), stdout=out, stderr=err, start_new_session=True)
            while process.poll() is None:
                timed_out = time.monotonic() - clock > timeout
                overflow = stdout.stat().st_size > 2000000 or stderr.stat().st_size > 2000000
                if timed_out or overflow:
                    os.killpg(process.pid, signal.SIGKILL)
                    break
                time.sleep(0.05)
            exit_code = process.wait()
        overflow = overflow or stdout.stat().st_size > 2000000 or stderr.stat().st_size > 2000000
    except Exception as error:
        launch_error = {"type": type(error).__name__, "message": str(error)}
    record = {"schema_version": 1, "role": role, "argv": argv, "cwd": str(cwd), "started_at_utc": started,
              "finished_at_utc": utc(), "elapsed_seconds": time.monotonic() - clock, "timeout_seconds": timeout,
              "timed_out": timed_out, "output_limit_exceeded": overflow, "exit_code": exit_code,
              "stdout": output_binding(output, stdout), "stderr": output_binding(output, stderr),
              "report": output_binding(output, report) if report.exists() else None}
    if launch_error is not None:
        record["launch_error"] = launch_error
    invocation = folder / "invocation.json"
    json_new(invocation, record)
    need(launch_error is None and not timed_out and not overflow and exit_code == 0 and report.exists(), "Reader did not complete successfully: " + role)
    need(stderr.stat().st_size == 0, "Unexpected reader stderr: " + role)
    return {"report": output_binding(output, report), "stdout": record["stdout"], "stderr": record["stderr"],
            "invocation": output_binding(output, invocation)}


def active_ownership(commands, repo, work, output, phase, source_claim_pin):
    git_output(commands, repo, work, ["fetch", "--no-tags", "--filter=blob:none", "origin", "refs/heads/" + BRANCH], "ownership-" + phase + "-fetch", timeout=600)
    head = git_text(commands, repo, work, ["rev-parse", "FETCH_HEAD"], "ownership-" + phase + "-head")
    need(HEX40.fullmatch(head) is not None, "Invalid live branch head")
    folder = output / "ownership" / phase
    claim = git_file(commands, repo, work, head, CLAIM_PATH, source_claim_pin, folder / "claim.json", "ownership-" + phase + "-claim")
    validate_claim(read_json(claim))
    ledger = folder / "ledger.md"
    commands.run(["git", "-C", str(repo), "show", head + ":SWARM_STATE.md"], repo, ledger, "ownership-" + phase + "-ledger", max_bytes=4000000)
    latest = latest_scope_record(regular(ledger).read_text())
    record = {"schema_version": 1, "phase": phase, "observed_at_utc": utc(), "repository": REPOSITORY, "branch": BRANCH,
              "observed_head": head, "expected_claim_commit": CLAIM, "session_id": SESSION, "scope": SCOPE, "active": True,
              "claim": {"path": CLAIM_PATH, **file_binding(claim)},
              "ledger": {"path": "SWARM_STATE.md", **file_binding(ledger)}, "latest_explicit_scope_record": latest}
    json_new(folder / "record.json", record)
    return output_binding(output, folder / "record.json")


def authenticate(args, commands, state):
    repo, work, output = args.repository, args.work, args.output
    state["stage"] = "activation and reviewed source identity"
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_EVENT_NAME") == "push", "Wrong hosted repository/branch/event")
    activation = os.environ.get("GITHUB_SHA", "")
    source_commit = args.source_commit
    need(HEX40.fullmatch(activation) is not None and HEX40.fullmatch(source_commit) is not None, "Invalid audit activation/source commit")
    state["audit_activation_commit"] = activation
    head = git_text(commands, repo, work, ["rev-parse", "HEAD"], "checkout-head")
    need(head == activation, "Actual checkout is not GITHUB_SHA")
    manifest_raw = regular(args.manifest).read_bytes()
    need(HEX64.fullmatch(args.manifest_sha256) is not None and hashlib.sha256(manifest_raw).hexdigest() == args.manifest_sha256,
         "Reviewed source manifest hash mismatch")
    manifest = unique_json(manifest_raw)
    roles = validate_manifest(manifest)
    manifest_repo_path = args.manifest.relative_to(repo).as_posix()
    relative(manifest_repo_path)
    git_output(commands, repo, work, ["fetch", "--no-tags", "--filter=blob:none", "--deepen=256", "origin", "refs/heads/" + BRANCH], "fetch-source-ancestry", timeout=900)
    for number, commit in enumerate(dict.fromkeys([source_commit, CLAIM, ACTIVATION, ARCHIVE_COMMIT])):
        git_output(commands, repo, work, ["fetch", "--no-tags", "--filter=blob:none", "origin", commit], "fetch-immutable-" + str(number), timeout=900)
    git_output(commands, repo, work, ["merge-base", "--is-ancestor", CLAIM, source_commit], "claim-source-ancestry")
    git_output(commands, repo, work, ["merge-base", "--is-ancestor", source_commit, activation], "source-activation-ancestry")
    source_manifest = git_output(commands, repo, work, ["show", source_commit + ":" + manifest_repo_path], "source-manifest")
    need(source_manifest == manifest_raw, "Source manifest differs from immutable packet")
    write_new(output / "provenance/source-control-manifest.json", manifest_raw)
    initial = git_file(commands, repo, work, CLAIM, CLAIM_PATH, INITIAL_CLAIM_PIN, output / "provenance/original-claim.json", "original-claim")
    validate_claim(read_json(initial))
    source_claim = git_file(commands, repo, work, source_commit, CLAIM_PATH, manifest["ownership_claim"],
                            output / "provenance/source-claim.json", "source-claim")
    validate_claim(read_json(source_claim))
    source_rows = []
    for role, row in sorted(roles.items()):
        current = within(repo, row["path"])
        need(file_binding(current) == bound(row), "Checked out reviewed source bytes mismatch: " + role)
        frozen = git_file(commands, repo, work, source_commit, row["path"], row, work / "source" / role, "source-" + role)
        need(regular(frozen).read_bytes() == regular(current).read_bytes(), "Frozen/current source mismatch")
        source_rows.append({"role": role, "path": row["path"], "source_commit": source_commit, **bound(row)})
    need(file_binding(Path(__file__)) == bound(roles["driver"]) and Path(__file__).absolute() == within(repo, roles["driver"]["path"]),
         "Executing driver is not reviewed source")
    template = git_output(commands, repo, work, ["show", source_commit + ":" + TEMPLATE_PATH], "workflow-template")
    need(template.count(b"@@SOURCE_PACKET_COMMIT@@") == 1 and template.count(b"@@SOURCE_MANIFEST_SHA256@@") == 1,
         "Prepared workflow substitution coverage mismatch")
    rendered = template.replace(b"@@SOURCE_PACKET_COMMIT@@", source_commit.encode()).replace(b"@@SOURCE_MANIFEST_SHA256@@", args.manifest_sha256.encode())
    actual_workflow = git_output(commands, repo, work, ["show", activation + ":" + WORKFLOW_PATH], "actual-workflow")
    need(rendered == actual_workflow == regular(within(repo, WORKFLOW_PATH)).read_bytes(), "Activated workflow differs from reviewed template")
    write_new(output / "provenance/prepared-workflow.yml", actual_workflow)
    context = {"schema_version": 1, "session_id": SESSION, "scope": SCOPE, "claim_commit": CLAIM,
               "audit_activation_commit": activation, "source_packet_commit": source_commit, "workflow_sha256": binding(actual_workflow)["sha256"],
               "source_control_manifest_sha256": args.manifest_sha256, "run_id": int(os.environ["GITHUB_RUN_ID"]),
               "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "repository": REPOSITORY, "branch": BRANCH,
               "original_run": {"id": RUN, "attempt": ATTEMPT, "activation": ACTIVATION, "workflow_id": ORIGINAL_WORKFLOW},
               "original_source_commit": SOURCE, "archive_commit": ARCHIVE_COMMIT, "read_only_permissions": {"contents": "read", "actions": "read"}}
    json_new(output / "provenance/activation-context.json", context)
    state["source_packet_commit"] = source_commit
    state["ownership_start"] = active_ownership(commands, repo, work, output, "start", manifest["ownership_claim"])
    state["stage"] = "original control closure before Python import"
    plan = unique_json(regular(work / "source/plan").read_bytes())
    index = unique_json(regular(work / "source/archive_index").read_bytes())
    need(plan["source_commit"] == SOURCE and plan["source_tree"] == SOURCE_TREE and plan["plan_path"] == PLAN_PATH, "Original source/plan identity mismatch")
    expected_controls = plan["harness_files"] + plan["adapter_files"] + [plan["source_materialization"]["request"], plan["source_materialization"]["commit_payload"]]
    need(len(expected_controls) == 23 and len({row["path"] for row in expected_controls}) == 23 and
         manifest["original_controls"] == expected_controls, "Exact21original controls and2materialization records required")
    control_root = work / "control"
    for number, row in enumerate(expected_controls):
        git_file(commands, repo, work, ACTIVATION, row["path"], row, within(control_root, row["path"]), "original-control-" + str(number))
    plan_path = git_file(commands, repo, work, ACTIVATION, PLAN_PATH, PLAN_PIN, within(control_root, PLAN_PATH), "original-plan")
    index_path = git_file(commands, repo, work, ARCHIVE_COMMIT, ARCHIVE_INDEX_PATH, INDEX_PIN, work / "original-archive-index.json", "original-archive-index")
    need(regular(plan_path).read_bytes() == regular(work / "source/plan").read_bytes() and regular(index_path).read_bytes() == regular(work / "source/archive_index").read_bytes(),
         "Original plan/index differs from frozen source copy")
    for group, directory in ((plan["adapter_files"], CONTROL), (plan["harness_files"], "verification/erdos128/session-46fb/harness")):
        expected_python = {PurePosixPath(row["path"]).name for row in group if row["path"].endswith(".py")}
        actual_python = {p.name for p in within(control_root, directory).glob("*.py")}
        need(actual_python == expected_python, "Original import-directory inventory mismatch")
    for path in control_root.rglob("*"):
        need(not path.is_symlink() and path.name != "__pycache__", "Unexpected original import tree entry")
    write_new(work / "receipt-only-authenticator.py", regular(work / "source/shard_reader").read_bytes())
    write_new(work / "authenticate_final_receipt.py", regular(work / "source/final_reader").read_bytes())
    write_new(output / "provenance/original-plan.json", regular(plan_path).read_bytes())
    write_new(output / "provenance/original-archive-index.json", regular(index_path).read_bytes())
    json_new(output / "provenance/control-bindings.json", {"source_files": source_rows, "original_commit": ACTIVATION,
             "original_controls": expected_controls, "all_original_controls_verified_before_import": True,
             "original_shard_reader": SHARD_READER_PIN, "new_final_reader": bound(roles["final_reader"])})
    state["stage"] = "actual original REST metadata"
    api_paths = {"run": f"repos/{REPOSITORY}/actions/runs/{RUN}/attempts/{ATTEMPT}",
                 "jobs": f"repos/{REPOSITORY}/actions/runs/{RUN}/attempts/{ATTEMPT}/jobs?per_page=100",
                 "artifacts": f"repos/{REPOSITORY}/actions/runs/{RUN}/artifacts?per_page=100"}
    metadata = {}
    for name, endpoint in api_paths.items():
        path = output / "metadata" / (name + ".json")
        commands.run(["gh", "api", "--hostname", "github.com", "-H", "Accept: application/vnd.github+json", "-H", "X-GitHub-Api-Version: 2022-11-28", endpoint],
                     repo, path, "original-api-" + name, timeout=120, max_bytes=4000000, api=True)
        metadata[name] = read_json(path)
    by_role = validate_metadata(metadata["run"], metadata["jobs"], metadata["artifacts"], index)
    json_new(output / "metadata/final-metadata.json", {**metadata, "artifact": by_role["final"][1]})
    state["stage"] = "original25 immutable ZIP materialization"
    archive_rows, archives = [], {}
    for role in ROLES + ["final"]:
        row, artifact = by_role[role]
        archive = git_file(commands, repo, work, ARCHIVE_COMMIT, row["path"], row, work / "archives" / (role + ".zip"), "archive-" + role)
        archives[role] = archive
        archive_rows.append({"role": role, "archive_commit": ARCHIVE_COMMIT, "repository_path": row["path"], **bound(row), "artifact": artifact,
                             "actual_git_object": row["git_blob"], "materialized_sha256_verified": True, "materialized_git_blob_verified": True})
        if role != "final":
            json_new(output / "metadata" / (role + "-artifact.json"), artifact)
    json_new(output / "provenance/archive-bindings.json", archive_rows)
    state["original_archive_bindings"] = archive_rows
    state["readers"] = {}
    for role in ROLES:
        state["stage"] = "unchanged original shard receipt reader " + role
        report = output / "readers" / role / "receipt-authentication.json"
        extraction = work / "shards" / role / "extracted"
        need(not extraction.exists(), "Shard extraction target not fresh")
        argv = [sys.executable, "-I", str(work / "receipt-only-authenticator.py"), "--artifact", str(archives[role]),
                "--metadata", str(output / "metadata" / (role + "-artifact.json")), "--role", role, "--extract", str(extraction), "--output", str(report)]
        state["readers"][role] = invoke_reader(output, role, argv, work, report, 600)
        data = read_json(report)
        need(data["status"] == "SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED" and data["shard_id"] == role and data["leaves"] == 53 and
             data["strict_proof_authentication"]["strict_compile_kernel_pairs"] == 68 and
             data["strict_proof_authentication"]["named_axiom_targets"] == 404 and
             data["local_auditor"] == SHARD_READER_PIN and data["object_body_reauthentication_performed_locally"] is False,
             "Shard receipt report differs from original gate")
        print(json.dumps({"role": role, "status": data["status"], "report": state["readers"][role]["report"]}, sort_keys=True), flush=True)
    state["stage"] = "bounded original final ZIP preflight and extraction"
    final_receipt = work / "final/extracted"
    extraction = safe_final_extract(archives["final"], final_receipt)
    json_new(output / "provenance/final-extraction.json", extraction)
    state["stage"] = "reviewed final receipt reader"
    report = output / "readers/final/receipt-authentication.json"
    argv = [sys.executable, "-I", str(work / "authenticate_final_receipt.py"), "--control-root", str(control_root), "--plan", str(plan_path),
            "--archive", str(archives["final"]), "--receipt", str(final_receipt), "--metadata", str(output / "metadata/final-metadata.json"),
            "--shard-reports", str(output / "readers"), "--output", str(report), "--require-pass"]
    state["readers"]["final"] = invoke_reader(output, "final", argv, work, report, 1800)
    final = read_json(report)
    need(final["status"] == FINAL_STATUS and final["complete"] is True and final["exit_code"] == 0 and final["failed_checks"] == [] and
         final["counts"] == COUNTS and final["reader"] == bound(roles["final_reader"]), "Final receipt gate did not pass exactly")
    need(final["new_lean_or_kernel_execution"] is False and final["archive_code_executed"] is False and
         final["new_object_body_reauthentication"] is False and final["new_object_header_validation"] is False and
         final["registered_H2_proved"] is False and final["full_Erdos128_proved"] is False and final["registered_stock_verdict"] is None,
         "Final receipt scope boundary changed")
    state["stage"] = "final source stability and fresh ownership"
    for role, row in roles.items():
        need(file_binding(within(repo, row["path"])) == bound(row) and file_binding(work / "source" / role) == bound(row), "Reviewed source changed during audit")
    for row in expected_controls:
        need(file_binding(within(control_root, row["path"])) == bound(row), "Original control changed during audit")
    need(file_binding(work / "receipt-only-authenticator.py") == SHARD_READER_PIN and
         file_binding(work / "authenticate_final_receipt.py") == bound(roles["final_reader"]) and file_binding(plan_path) == PLAN_PIN and
         file_binding(index_path) == INDEX_PIN and regular(args.manifest).read_bytes() == manifest_raw, "Executable/plan/index/manifest changed during audit")
    state["ownership_finish"] = active_ownership(commands, repo, work, output, "finish", manifest["ownership_claim"])
    need(git_text(commands, repo, work, ["rev-parse", "HEAD"], "final-checkout-head") == activation, "Checkout changed during audit")
    state.update(status=COMPLETE_STATUS, complete=True, counts=final["counts"], original_archive_bindings=archive_rows,
                 source_control_manifest=output_binding(output, output / "provenance/source-control-manifest.json"),
                 prepared_workflow=output_binding(output, output / "provenance/prepared-workflow.yml"),
                 original_run={"id": RUN, "attempt": ATTEMPT, "activation": ACTIVATION, "workflow_id": ORIGINAL_WORKFLOW},
                 original_source_commit=SOURCE, original_source_tree=SOURCE_TREE, original_archive_commit=ARCHIVE_COMMIT,
                 original_d2_donor_receipt_authenticated=True, original_rows_1_4_receipt_authenticated=True,
                 object_body_reauthentication_performed_locally=False, new_object_header_validation=False,
                 new_lean_or_kernel_execution=False, archive_code_executed=False, full_Erdos128_proved=False,
                 registered_H2_proved=False, registered_stock_verdict=None, upstream_submission_or_merge=False,
                 credit="Original mathematics/source/native proofs:46fb and inherited authors;941d provenance/capacity;026b receipt closeout only.")


def finalize_output(output, state, commands):
    json_new(output / "operations/commands.json", {"schema_version": 1, "commands": commands.rows})
    state["finished_at_utc"] = utc()
    json_new(output / "audit-summary.json", state)
    rows = []
    for path in sorted(output.rglob("*")):
        need(not path.is_symlink(), "Symlink inside uploaded output")
        if path.is_file():
            rows.append(output_binding(output, path))
        else:
            need(path.is_dir(), "Special file inside uploaded output")
    need([r["path"] for r in rows] == sorted(set(r["path"] for r in rows)), "Output manifest ordering/uniqueness mismatch")
    json_new(output / "AUDIT_OUTPUT_MANIFEST.json", {"schema_version": 1, "session_id": SESSION, "scope": SCOPE, "claim_commit": CLAIM,
             "audit_activation_commit": state.get("audit_activation_commit"), "status": state["status"], "complete": state["complete"], "files": rows})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repository", "manifest", "work", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--source-commit", required=True)
    args = parser.parse_args()
    for key in ("repository", "manifest", "work", "output"):
        setattr(args, key, no_symlinks(getattr(args, key)))
    need(args.repository.is_dir() and args.manifest.is_relative_to(args.repository), "Invalid repository/manifest layout")
    need(not args.work.exists() and not args.output.exists() and not args.work.is_relative_to(args.output) and
         not args.output.is_relative_to(args.work) and not args.work.is_relative_to(args.repository) and
         not args.output.is_relative_to(args.repository), "Work/output must be new disjoint directories outside checkout")
    args.work.mkdir(parents=True)
    args.output.mkdir(parents=True)
    commands = Commands(args.output)
    state = {"schema_version": 1, "session_id": SESSION, "scope": SCOPE, "claim_commit": CLAIM,
             "started_at_utc": utc(), "status": FAILED_STATUS, "complete": False, "stage": "initialization",
             "object_body_reauthentication_performed_locally": False, "new_lean_or_kernel_execution": False, "archive_code_executed": False}
    code = 1
    try:
        authenticate(args, commands, state)
        code = 0
    except Exception as error:
        state.update(status=FAILED_STATUS, complete=False)
        failure = {"schema_version": 1, "session_id": SESSION, "scope": SCOPE, "status": FAILED_STATUS, "complete": False,
                   "stage": state["stage"], "type": type(error).__name__, "message": str(error), "traceback": traceback.format_exc(),
                   "new_lean_or_kernel_execution": False, "archive_code_executed": False, "object_body_reauthentication_performed_locally": False}
        json_new(args.output / "failure.json", failure)
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
    finalize_output(args.output, state, commands)
    print(json.dumps({"status": state["status"], "complete": state["complete"], "exit_code": code,
                      "summary": output_binding(args.output, args.output / "audit-summary.json"),
                      "manifest": output_binding(args.output, args.output / "AUDIT_OUTPUT_MANIFEST.json")}, sort_keys=True))
    return code


if __name__ == "__main__":
    sys.exit(main())
