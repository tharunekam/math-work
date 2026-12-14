#!/usr/bin/env python3
"""Recover authenticated diagnostics from one failed geometry run; execute no archive content."""
import argparse
from collections import Counter
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import secrets
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "tharunekam/math-work"
RUN_ID = 49227921378
ARTIFACT_ID = 16725013656
ARTIFACT_NAME = "e128-fin10-geometry-3kmy-49227921378-1"
ARTIFACT_BYTES = 33153987
ARTIFACT_SHA256 = "a5f085af8076b22a92d10f584fe90c826bde050eefca21d311c29f19782b73e5"
EVENT_COMMIT = "96e46b41aeaffc7668214f7e2a1b10ce19bd4ca6"
SOURCE_COMMIT = "0c60aed8c2af84d7fc57dd369a97d57c4986980d"
REQUEST_SHA256 = "3e7a8a2f9c71cda4927ddda81c5fc417dd0112df07046167b97963ba9887aeaf"
BRANCH = "swarm/problem-Erdos128.erdos_128"
PREFIX = "e128-3kmy-verification/"
MAX_MEMBER_BYTES = 64 * 1024 * 1024
MAX_PRINT_BYTES = 128 * 1024

class DiagnosticFailure(Exception):
    pass

def require(condition, label):
    if not condition:
        raise DiagnosticFailure(label)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def binding(data):
    return {
        "bytes": len(data),
        "sha256": digest(data),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }

def require_binding(data, expected, label):
    actual = binding(data)
    require(all(actual[key] == expected[key] for key in actual), label)
    return actual

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api_request(path, token):
    return urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + path,
        headers={
            "Authorization": "Bearer " + token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "e128-fin10-selected-diagnostic-reader",
        },
    )

def api_json(path, token):
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(api_request(path, token), timeout=60) as response:
            require(response.status == 200, "metadata HTTP status")
            raw = response.read(2 * 1024 * 1024 + 1)
        require(len(raw) <= 2 * 1024 * 1024, "metadata size bound")
        return json.loads(raw)
    except DiagnosticFailure:
        raise
    except Exception:
        raise DiagnosticFailure("metadata retrieval failed") from None

def archive_bytes(token):
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(api_request("/actions/artifacts/" + str(ARTIFACT_ID) + "/zip", token), timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "artifact API redirect status")
        location = error.headers.get("Location")
        error.close()
    except Exception:
        raise DiagnosticFailure("artifact API retrieval failed") from None
    else:
        response.close()
        raise DiagnosticFailure("artifact API unexpectedly returned a direct response")
    require(location and urllib.parse.urlsplit(location).scheme == "https", "artifact redirect HTTPS")
    # A fresh request is deliberately used: no API Authorization header follows the redirect.
    target = urllib.request.Request(location, headers={"User-Agent": "e128-fin10-selected-diagnostic-reader"})
    data = bytearray()
    try:
        with urllib.request.urlopen(target, timeout=120) as payload:
            require(payload.status == 200, "artifact payload HTTP status")
            while True:
                block = payload.read(1024 * 1024)
                if not block:
                    break
                data.extend(block)
                require(len(data) <= ARTIFACT_BYTES, "artifact payload exceeds exact size")
    except DiagnosticFailure:
        raise
    except Exception:
        raise DiagnosticFailure("artifact payload retrieval failed") from None
    require(len(data) == ARTIFACT_BYTES and digest(data) == ARTIFACT_SHA256, "artifact size or digest mismatch")
    return bytes(data)

def safe_member_name(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
            "unsafe ZIP member name")
    require(not PurePosixPath(name).is_absolute()
            and all(part not in ("", ".", "..") and ":" not in part
                    for part in name.rstrip("/").split("/")), "unsafe ZIP member path")

def inspect(token, output):
    metadata = api_json("/actions/artifacts/" + str(ARTIFACT_ID), token)
    require(metadata.get("id") == ARTIFACT_ID and metadata.get("name") == ARTIFACT_NAME,
            "artifact metadata identity")
    require(metadata.get("size_in_bytes") == ARTIFACT_BYTES
            and metadata.get("digest") == "sha256:" + ARTIFACT_SHA256
            and metadata.get("expired") is False, "artifact metadata size, digest or expiry")
    origin = metadata.get("workflow_run", {})
    require(origin.get("id") == RUN_ID and origin.get("head_sha") == EVENT_COMMIT
            and origin.get("head_branch") == BRANCH, "artifact origin")
    run = api_json("/actions/runs/" + str(RUN_ID), token)
    require(run.get("id") == RUN_ID and run.get("head_sha") == EVENT_COMMIT
            and run.get("head_branch") == BRANCH and run.get("run_attempt") == 1
            and run.get("status") == "completed" and run.get("conclusion") == "failure",
            "failed run identity")
    source = api_json("/git/commits/" + SOURCE_COMMIT, token)
    require(source.get("sha") == SOURCE_COMMIT, "source commit identity")
    archive = archive_bytes(token)
    selected = {}
    with zipfile.ZipFile(io.BytesIO(archive)) as contents:
        entries = contents.infolist()
        names = [entry.filename for entry in entries]
        require(len(names) == len(set(names)), "duplicate ZIP member")
        for entry in entries:
            safe_member_name(entry.filename)
            kind = (entry.external_attr >> 16) & 0o170000
            require(kind in (0, 0o040000, 0o100000), "ZIP contains non-regular member")
        by_name = {entry.filename: entry for entry in entries}
        def read(name):
            safe_member_name(name)
            key = PREFIX + name
            require(key in by_name and not by_name[key].is_dir(), "selected ZIP member missing")
            require(0 <= by_name[key].file_size <= MAX_MEMBER_BYTES, "selected member size bound")
            data = contents.read(key)
            require(len(data) == by_name[key].file_size, "selected member length")
            selected[name] = data
            return data
        sums = {}
        for line in read("SHA256SUMS").decode("utf-8").splitlines():
            value, separator, name = line.partition("  ")
            require(separator and re.fullmatch(r"[0-9a-f]{64}", value), "SHA256SUMS syntax")
            safe_member_name(name)
            require(name not in sums, "duplicate SHA256SUMS entry")
            sums[name] = value
        def checked(name):
            raw = read(name)
            require(name in sums and digest(raw) == sums[name], "selected SHA256SUMS mismatch")
            return raw
        verdict_raw = checked("verdict.json")
        commands_raw = checked("commands.json")
        request_raw = checked("request.json")
        runtime_raw = checked("runtime.json")
        verdict, commands, request, runtime = [
            json.loads(raw) for raw in (verdict_raw, commands_raw, request_raw, runtime_raw)
        ]
        require(digest(request_raw) == REQUEST_SHA256, "frozen request digest")
        require_binding(request_raw, verdict["request"], "verdict request binding")
        require_binding(runtime_raw, verdict["runtime"], "verdict runtime binding")
        require(request.get("source_commit") == SOURCE_COMMIT
                and request.get("source_tree") == source["tree"]["sha"]
                and request.get("kind") == "E128_FIN10_GEOMETRY"
                and request.get("repair_scope") == "fin10_geometry_closure_3kmy",
                "request source or scope")
        require(verdict.get("status") == "failed" and str(verdict.get("github_run")) == str(RUN_ID)
                and verdict.get("github_sha") == EVENT_COMMIT
                and verdict.get("source_commit") == SOURCE_COMMIT
                and verdict.get("source_tree") == request["source_tree"]
                and verdict.get("registered_stock_verdict") is None, "failed verdict identity")
        require(runtime.get("status") == "prepared" and runtime.get("pins") == request.get("pins"),
                "runtime preparation binding")
        failed = [(index, row) for index, row in enumerate(commands)
                  if row.get("exit_code") != 0 or row.get("timed_out") or row.get("launch_error")]
        require(len(failed) == 1 and failed[0][1].get("label") == "compile-RouterFinal",
                "unexpected failed command set")
        failed_index, failure = failed[0]
        streams = {}
        for channel in ("stdout", "stderr"):
            item = failure[channel]
            name = item["path"]
            require(re.fullmatch(r"[0-9]{4}-[A-Za-z0-9_.-]+\." + channel, name),
                    "failed stream path")
            raw = checked(name)
            require_binding(raw, item, "failed stream command binding")
            streams[channel] = raw

    # Only selected original metadata and failed streams are copied; no extracted object is executed.
    for name, data in selected.items():
        require("/" not in name, "selected output must be a basename")
        (output / name).write_bytes(data)
    stage_counts = dict(Counter(row["kind"] for row in verdict.get("stages", [])))
    summary = {
        "status": "authenticated_failed_geometry_diagnostics",
        "session_id": "sess-20261214-0602-3kmy",
        "source_run_id": RUN_ID, "source_event_commit": EVENT_COMMIT,
        "source_commit": SOURCE_COMMIT, "source_tree": request["source_tree"],
        "artifact_id": ARTIFACT_ID, "artifact_bytes": ARTIFACT_BYTES,
        "artifact_sha256": ARTIFACT_SHA256, "request_sha256": REQUEST_SHA256,
        "diagnostic_event_commit": os.environ.get("GITHUB_SHA"),
        "reader_source": binding(Path(__file__).read_bytes()),
        "original_verdict_status": verdict["status"], "original_error": verdict.get("error"),
        "registered_stock_verdict": None,
        "passed_stage_counts": stage_counts, "command_count": len(commands),
        "failed_command_index": failed_index, "failed_command": failure,
        "selected_original_bytes": {name: binding(data) for name, data in selected.items()},
        "proof_execution_performed": False,
        "scope": "Selected authenticated diagnostics only; no proof rerun or new theorem acceptance.",
    }
    (output / "authentication.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print("AUTHENTICATED_GEOMETRY_DIAGNOSTIC", flush=True)
    compact = {key: summary[key] for key in (
        "source_run_id", "source_event_commit", "source_commit", "artifact_id",
        "artifact_sha256", "original_verdict_status", "original_error", "passed_stage_counts",
        "command_count", "failed_command_index", "proof_execution_performed")}
    print(json.dumps(compact, sort_keys=True), flush=True)
    print("COMMAND_INDEX", flush=True)
    for index, row in enumerate(commands):
        print(json.dumps({"index": index, "label": row["label"], "exit": row.get("exit_code"),
                          "seconds": row.get("seconds"), "timed_out": bool(row.get("timed_out"))},
                         sort_keys=True), flush=True)
    marker = secrets.token_hex(16)
    print("::stop-commands::" + marker, flush=True)
    for channel, data in streams.items():
        print("FAILED_" + channel.upper() + "_BEGIN bytes=" + str(len(data)), flush=True)
        print(data[:MAX_PRINT_BYTES].decode("utf-8", errors="replace"), flush=True)
        if len(data) > MAX_PRINT_BYTES:
            print("[Display truncated; selected artifact retains the complete authenticated stream.]", flush=True)
        print("FAILED_" + channel.upper() + "_END", flush=True)
    print("::" + marker + "::", flush=True)
    return 0

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    output = Path(args.output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    require(not any(output.iterdir()), "diagnostic output directory must be empty")
    try:
        token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        require(bool(token), "read-only Actions token missing")
        return inspect(token, output)
    except DiagnosticFailure as error:
        failure = {"status": "diagnostic_authentication_failed", "reason": str(error),
                   "artifact_id": ARTIFACT_ID, "source_run_id": RUN_ID,
                   "proof_execution_performed": False}
    except Exception as error:
        # Do not print exception text, response headers, signed URLs or authorization material.
        failure = {"status": "diagnostic_reader_failed", "exception_type": type(error).__name__,
                   "artifact_id": ARTIFACT_ID, "source_run_id": RUN_ID,
                   "proof_execution_performed": False}
    (output / "authentication-failed.json").write_text(json.dumps(failure, indent=2, sort_keys=True) + "\n")
    print(json.dumps(failure, sort_keys=True), file=sys.stderr, flush=True)
    return 1

if __name__ == "__main__":
    sys.exit(main())
