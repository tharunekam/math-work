#!/usr/bin/env python3
"""Acquire original row682 evidence and run only its unchanged reconciler.

Session sess-20261214-0559-qx4d. Read-only GitHub GETs; no Lean or Git commands.
Authentication of a failed proof remains a failed proof in the emitted result.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import base64
import hashlib
import json
import os
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPO = "tharunekam/math-work"
RUN = 49238259127
JOB = 151478266150
ATTEMPT = 1
ACTIVATION = "cdcb4f21cbe0a65d0e06c3c783770f45901c3658"
WORKFLOW = ".github/workflows/e1052-row682-qx4d.yml"
COLLECTOR_COMMIT = "e59f07f81b3bfbb7f49e94be13d6246a942676f3"
COLLECTOR_PATH = "verification/erdos1052/session-qx4d/row682/recovery/reconcile.py"
COLLECTOR = {"bytes": 32564,
             "sha256": "c85a566efabb335453e4e4e7de9fda56113226e6d66e62d7c0c0e757a8165c2b",
             "git_blob": "666fc1fe6bf62f574dbacb30df06073e429f058a"}
ARTIFACTS = {
    "prepared": {"id": 16727593741, "size_in_bytes": 3562313,
                 "digest": "sha256:510c13882b31540400d0d5225685865edb2cdc836f971cec1e07ee4b80e9f25b"},
    "complete": {"id": 16726909607, "size_in_bytes": 9533226,
                 "digest": "sha256:e2672afab18c28c4c717076a2a5bdd3ae534f22663394740e5487814ffdd6cb2"},
}
API = "https://api.github.com/repos/" + REPO + "/"
TRANSIENT = {408, 429, 500, 502, 503, 504}

def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_binding(path):
    digest, size = hashlib.sha256(), 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            size += len(chunk)
            digest.update(chunk)
    return {"bytes": size, "sha256": digest.hexdigest()}


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


class SafeRedirects(urllib.request.HTTPRedirectHandler):
    def __init__(self):
        super().__init__()
        self.hosts = []

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        target = urllib.parse.urlsplit(newurl)
        host = target.hostname or ""
        need(target.scheme == "https" and target.username is None and target.password is None,
             "Non-HTTPS or credential-bearing redirect rejected")
        need(host == "api.github.com" or host.endswith(".blob.core.windows.net") or
             host.endswith(".githubusercontent.com") or host.endswith(".s3.amazonaws.com"),
             "Unexpected GitHub download host")
        self.hosts.append(host)
        # Never forward the GitHub bearer token to an external download origin.
        forwarded = {"User-Agent": "e1052-row682-qx4d-collector", "Accept": "application/octet-stream"}
        if host == "api.github.com":
            forwarded = dict(req.headers)
        return urllib.request.Request(newurl, headers=forwarded, method="GET")


def strict_json(raw):
    def unique(pairs):
        output = {}
        for key, value in pairs:
            need(key not in output, "Duplicate JSON key: " + key)
            output[key] = value
        return output
    def nonfinite(value):
        raise RuntimeError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=nonfinite)


def emit(label, raw):
    print("QX4D_ROW682_" + label + "_BINDING " +
          json.dumps({"bytes": len(raw), "sha256": sha(raw)}), flush=True)
    print("QX4D_ROW682_" + label + "_JSON_BEGIN", flush=True)
    sys.stdout.buffer.write(raw)
    sys.stdout.buffer.flush()
    print("QX4D_ROW682_" + label + "_JSON_END", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    root = args.results.resolve()
    need(not root.exists() or not any(root.iterdir()), "Use a fresh empty collection directory")
    root.mkdir(parents=True, exist_ok=True)
    receipt = {
        "schema": "e1052-row682-read-only-acquisition-v1",
        "session": "sess-20261214-0559-qx4d",
        "source_run_id": RUN, "source_job_id": JOB, "source_run_attempt": ATTEMPT,
        "source_activation": ACTIVATION, "collector_commit": COLLECTOR_COMMIT,
        "collector_path": COLLECTOR_PATH, "collector_pin": COLLECTOR,
        "source_artifacts": ARTIFACTS, "started_at": now(),
        "success": False, "authentication_succeeded": False, "native_row_verified": False,
        "proof_outcome": None, "stock_verdict": None, "registered_H3_proved": False,
        "root_proved": False, "lean_rerun": False, "git_writes": False,
        "errors": [], "retrievals": [],
        "execution": {key: os.environ.get(key) for key in
                      ["GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"]},
    }
    token = os.environ.get("GITHUB_TOKEN", "")
    redirects = SafeRedirects()
    opener = urllib.request.build_opener(redirects)

    def get(relative, name):
        url = API + relative
        destination = root / name
        for attempt in range(1, 5):
            temporary = root / (name + ".attempt" + str(attempt) + ".partial")
            redirects.hosts = []
            record = {"url": url, "path": name, "attempt": attempt, "started_at": now()}
            receipt["retrievals"].append(record)
            delay = min(2 ** attempt, 16)
            try:
                request = urllib.request.Request(url, method="GET", headers={
                    "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                    "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "e1052-row682-qx4d-collector",
                })
                with opener.open(request, timeout=60) as response, temporary.open("wb") as target:
                    need(response.status == 200, "Unexpected successful response status")
                    record["status"] = response.status
                    record["headers"] = {key: response.headers[key] for key in
                        ["Date", "ETag", "X-GitHub-Request-Id", "Content-Type", "Content-Length"]
                        if key in response.headers}
                    while chunk := response.read(1024 * 1024):
                        target.write(chunk)
                temporary.replace(destination)
                record.update(file_binding(destination))
                record["completed_at"] = now()
                record["redirect_hosts"] = list(redirects.hosts)
                return destination
            except urllib.error.HTTPError as error:
                record["status"] = error.code
                record["error"] = "HTTP " + str(error.code)
                record["redirect_hosts"] = list(redirects.hosts)
                retry = error.code in TRANSIENT or (error.code == 403 and
                        error.headers.get("X-RateLimit-Remaining") == "0")
                wait = error.headers.get("Retry-After")
                reset = error.headers.get("X-RateLimit-Reset")
                if wait is not None:
                    try:
                        delay = max(delay, float(wait))
                    except ValueError:
                        retry = False
                elif error.code == 403 and reset is not None:
                    try:
                        delay = max(delay, float(reset) - time.time() + 1)
                    except ValueError:
                        retry = False
                record["retry_delay_seconds"] = delay
                error.close()
                need(retry and attempt < 4 and 0 <= delay <= 60, "Read-only GET failed: " + record["error"])
            except (urllib.error.URLError, TimeoutError, ConnectionError) as error:
                record["error"] = type(error).__name__
                record["redirect_hosts"] = list(redirects.hosts)
                need(attempt < 4, "Read-only GET transport retries exhausted")
            if temporary.exists():
                record["partial_path"] = temporary.name
                record["partial_binding"] = file_binding(temporary)
            record["completed_at"] = now()
            time.sleep(delay)
        raise RuntimeError("Unreachable GET retry exhaustion")


    try:
        need(token and os.environ.get("GITHUB_REPOSITORY") == REPO,
             "Missing read token or wrong execution repository")
        source_api = get("contents/" + COLLECTOR_PATH + "?ref=" + COLLECTOR_COMMIT,
                         "reconcile.py.api.json")
        source = strict_json(source_api.read_bytes())
        need(source.get("encoding") == "base64" and source.get("sha") == COLLECTOR["git_blob"]
             and source.get("path") == COLLECTOR_PATH, "Wrong immutable collector source identity")
        raw = base64.b64decode("".join(source["content"].split()), validate=True)
        need({"bytes": len(raw), "sha256": sha(raw), "git_blob": git_blob(raw)} == COLLECTOR,
             "Downloaded collector bytes differ from reviewed source")
        collector_path = root / "reconcile.py"
        collector_path.write_bytes(raw)
        compile(raw, str(collector_path), "exec")

        run_path = get("actions/runs/" + str(RUN), "run.json")
        jobs_path = get("actions/runs/" + str(RUN) + "/attempts/" + str(ATTEMPT) +
                        "/jobs?per_page=100", "jobs.json")
        artifacts_path = get("actions/runs/" + str(RUN) + "/artifacts?per_page=100", "artifacts.json")
        run, jobs, artifacts = [strict_json(path.read_bytes())
                                for path in [run_path, jobs_path, artifacts_path]]
        need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == ACTIVATION
             and run["repository"]["full_name"] == REPO and run["path"] == WORKFLOW
             and run["event"] == "push" and run["head_branch"] == "swarm/problem-Erdos1052.erdos_1052"
             and run["status"] == "completed", "Wrong or nonterminal original workflow run")
        need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Missing or unexpected original jobs")
        job = jobs["jobs"][0]
        need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT
             and job["head_sha"] == ACTIVATION and job["status"] == "completed",
             "Wrong or nonterminal original job")
        receipt["original_conclusions"] = {"run": run["conclusion"], "job": job["conclusion"]}
        need(artifacts["total_count"] == len(artifacts["artifacts"]) == 2,
             "Missing or unexpected original artifact inventory")
        selected = {}
        for stage, pin in ARTIFACTS.items():
            expected_name = f"e1052-row682-{stage}-qx4d-{RUN}-{ATTEMPT}"
            matches = [item for item in artifacts["artifacts"] if item["id"] == pin["id"]]
            need(len(matches) == 1, "Missing or duplicate pinned " + stage + " artifact")
            artifact = matches[0]
            need({key: artifact[key] for key in pin} == pin and artifact["name"] == expected_name
                 and artifact["expired"] is False and artifact["workflow_run"]["id"] == RUN
                 and artifact["workflow_run"]["head_sha"] == ACTIVATION,
                 "Wrong pinned " + stage + " artifact metadata")
            selected[stage] = artifact
        log_path = get("actions/jobs/" + str(JOB) + "/logs", "job.log")
        for stage, artifact in selected.items():
            archive = get("actions/artifacts/" + str(artifact["id"]) + "/zip", stage + ".zip")
            need(file_binding(archive) == {"bytes": artifact["size_in_bytes"],
                 "sha256": artifact["digest"].removeprefix("sha256:")},
                 "Original " + stage + " ZIP size/SHA256 mismatch")
        input_names = ["reconcile.py.api.json", "reconcile.py", "run.json", "jobs.json",
                       "artifacts.json", "job.log", "prepared.zip", "complete.zip"]
        before = {name: file_binding(root / name) for name in input_names}
        receipt["input_bindings_before"] = before
        output = root / "reconciled"
        command = [sys.executable, "-I", str(collector_path),
                   "--run", str(run_path), "--jobs", str(jobs_path),
                   "--artifacts", str(artifacts_path), "--job-log", str(log_path),
                   "--prepared-zip", str(root / "prepared.zip"),
                   "--complete-zip", str(root / "complete.zip"), "--output", str(output)]
        started = time.monotonic()
        receipt["command"] = {"argv": command, "cwd": str(root), "exit_code": None,
                              "timeout_seconds": 600, "timed_out": False}
        try:
            with (root / "reconcile.stdout").open("wb") as out, (root / "reconcile.stderr").open("wb") as err:
                proc = subprocess.run(command, cwd=root, stdout=out, stderr=err, timeout=600,
                                      env={"PATH": os.environ.get("PATH", ""), "LANG": "C.UTF-8"})
            receipt["command"]["exit_code"] = proc.returncode
        except subprocess.TimeoutExpired:
            receipt["command"]["timed_out"] = True
            raise RuntimeError("Read-only reconciliation exceeded 600 seconds")
        finally:
            receipt["command"]["elapsed_seconds"] = round(time.monotonic() - started, 3)
            for name in ["reconcile.stdout", "reconcile.stderr"]:
                receipt[name] = file_binding(root / name)
        result_raw = (output / "reconciliation.json").read_bytes()
        result = strict_json(result_raw)
        expected = {"schema": "e1052-row682-authenticated-reconciliation-v1",
                    "session": "sess-20261214-0559-qx4d", "run_id": RUN, "job_id": JOB,
                    "attempt": ATTEMPT, "activation": ACTIVATION, "registered_H3_proved": False,
                    "root_proved": False, "stock_verdict": None,
                    "collector_executes_Lean": False, "collector_writes_Git": False}
        need(all(type(result.get(key)) is type(value) and result[key] == value
                 for key, value in expected.items()), "Wrong reconciliation identity or scope")
        need(proc.returncode == 0 and result["authentication_status"] == "passed",
             "Original evidence did not authenticate")
        outcome = result["proof_outcome"]
        need(outcome in {"PROVED_EXACT_ROW_682", "FAILED", "NO_COMPLETE_PROOF_RECEIPT"}
             and result["native_row_verified"] is (outcome == "PROVED_EXACT_ROW_682"),
             "Ambiguous proof outcome in reconciliation")
        after = {name: file_binding(root / name) for name in input_names}
        receipt["input_bindings_after"] = after
        need(before == after, "Downloaded original inputs or exact collector changed")
        receipt.update(success=True, authentication_succeeded=True,
                       native_row_verified=result["native_row_verified"], proof_outcome=outcome)
    except Exception as error:
        receipt["errors"].append({"type": type(error).__name__, "message":
            str(error) if isinstance(error, (RuntimeError, ValueError, KeyError)) else type(error).__name__})
    finally:
        receipt["completed_at"] = now()
        receipt["input_and_command_files"] = [
            {"path": path.name, **file_binding(path)}
            for path in sorted(root.iterdir()) if path.is_file()
        ]
        result_path = root / "reconciled/reconciliation.json"
        if result_path.is_file():
            receipt["reconciliation"] = file_binding(result_path)
        raw = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
        (root / "acquisition.json").write_bytes(raw)
        emit("ACQUISITION", raw)
        if result_path.is_file():
            emit("RECONCILIATION", result_path.read_bytes())
    return 0 if receipt["authentication_succeeded"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
