#!/usr/bin/env python3
"""Collect original endpoint artifacts and run the unchanged reviewed reconciler.

Session: sess-20261214-0559-qx4d. Read-only GitHub GETs; no Lean execution.
This file is inert until the prepared workflow is reviewed and activated.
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
RUN = 49226307819
ATTEMPT = 1
ACTIVATION = "7c834556234896b3bf9144da82a187afb7f37d5a"
COLLECTOR_COMMIT = "f4034c34a38e04789c5e02c7cd1e84602bd93d63"
AREA = "verification/erdos1052/session-qx4d/endpoints"
PINS = [
    ("reconcile.py", COLLECTOR_COMMIT, AREA + "/collector/reconcile.py", 33266,
     "c4ef4742613fbdca7cfdf9f64fde41db3345cb40a0ccd595c5b10f91d6eb6ddf",
     "e08b4ae6d70ebc6e3a053e1a3d4ec5e65a815cc4"),
    ("request.json", ACTIVATION, AREA + "/gate/request.json", 8474,
     "a3e55a5e3899a95c3d9171c2abedecb38ceedbe1d813f297c635f76bbd587125",
     "bcb6c5f7c0249feb4352cf0c3c8a675d88905e58"),
]
JOBS = {"UnitaryEndpointExclusions": 151439438199, "UnitaryNextSeedBounds": 151439438558}
ARTIFACTS = {
    "UnitaryEndpointExclusions": {"id": 16724278321, "size_in_bytes": 1274523,
        "digest": "sha256:5fda79e7f4eaf901eb15c9f10e508979830452a34a54ea5b27460b1752c3bfab"},
    "UnitaryNextSeedBounds": {"id": 16725245271, "size_in_bytes": 1273145,
        "digest": "sha256:95f0766947f17dce3c0ace5b3bcd9d864b60cb2a0b47cf3387fb475ea830c3a4"},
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
        forwarded = {"User-Agent": "e1052-qx4d-read-only-collector", "Accept": "application/octet-stream"}
        if host == "api.github.com":
            forwarded = dict(req.headers)
        return urllib.request.Request(newurl, headers=forwarded, method="GET")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    root = args.results.resolve()
    need(not root.exists() or not any(root.iterdir()), "Use a fresh empty collection directory")
    root.mkdir(parents=True, exist_ok=True)
    receipt = {
        "schema": "e1052-qx4d-read-only-collection-v1", "session": "sess-20261214-0559-qx4d",
        "source_run_id": RUN, "source_run_attempt": ATTEMPT, "source_activation": ACTIVATION,
        "collector_commit": COLLECTOR_COMMIT, "source_artifacts": ARTIFACTS,
        "started_at": now(), "success": False,
        "official_stock_verdict": None, "lean_rerun": False, "errors": [], "retrievals": [],
        "execution": {"repository": os.environ.get("GITHUB_REPOSITORY"),
                      "commit": os.environ.get("GITHUB_SHA"),
                      "run_id": os.environ.get("GITHUB_RUN_ID"),
                      "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")},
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
                    "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "e1052-qx4d-read-only-collector",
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
        need(token and os.environ.get("GITHUB_REPOSITORY") == REPO, "Missing token or wrong execution repository")
        pinned_before = {}
        for name, commit, path, size, digest, expected_blob in PINS:
            response_path = get("contents/" + path + "?ref=" + commit, name + ".api.json")
            response = json.loads(response_path.read_bytes())
            need(response.get("encoding") == "base64" and response.get("sha") == expected_blob,
                 "Pinned GitHub source identity mismatch: " + name)
            raw = base64.b64decode(response["content"])
            need((len(raw), sha(raw), git_blob(raw)) == (size, digest, expected_blob),
                 "Pinned source bytes mismatch: " + name)
            (root / name).write_bytes(raw)
            pinned_before[name] = {"bytes": size, "sha256": digest}
        receipt["pinned_inputs_before"] = pinned_before

        # Import only after checking the exact reviewed script's bytes and Git blob.
        import runpy
        checker = runpy.run_path(str(root / "reconcile.py"), run_name="qx4d_authenticated_collector")
        checker["read_request"]((root / "request.json").read_bytes())
        run_path = get("actions/runs/" + str(RUN), "run.json")
        jobs_path = get("actions/runs/" + str(RUN) + "/attempts/" + str(ATTEMPT) + "/jobs?per_page=100", "jobs.json")
        artifacts_path = get("actions/runs/" + str(RUN) + "/artifacts?per_page=100", "artifacts.json")
        metadata = checker["validate_metadata"](*[
            checker["strict_json"](p.read_bytes()) for p in [run_path, jobs_path, artifacts_path]
        ])
        for module, job_id in JOBS.items():
            need(metadata[module]["job"]["id"] == job_id, "Unexpected source job")
            get("actions/jobs/" + str(job_id) + "/logs", module + ".log")
            artifact = metadata[module]["artifact"]
            need({key: artifact[key] for key in ARTIFACTS[module]} == ARTIFACTS[module],
                 "Artifact differs from the independently observed terminal metadata")
            zip_path = get("actions/artifacts/" + str(artifact["id"]) + "/zip", module + ".zip")
            need(file_binding(zip_path) == {"bytes": artifact["size_in_bytes"],
                 "sha256": artifact["digest"].removeprefix("sha256:")}, "Downloaded ZIP/API digest mismatch")

        output = root / "reconciled"
        command = [sys.executable, "-I", str(root / "reconcile.py"),
                   "--run-json", str(run_path), "--jobs-json", str(jobs_path),
                   "--artifacts-json", str(artifacts_path), "--request-json", str(root / "request.json"),
                   "--output-dir", str(output)]
        for module in JOBS:
            command += ["--job-log", module + "=" + str(root / (module + ".log")),
                        "--artifact-zip", module + "=" + str(root / (module + ".zip"))]
        started = time.monotonic()
        receipt["command"] = {"argv": command, "cwd": str(Path.cwd()), "exit_code": None,
                              "timeout_seconds": 600, "timed_out": False}
        try:
            with (root / "reconcile.stdout").open("wb") as out, (root / "reconcile.stderr").open("wb") as err:
                proc = subprocess.run(command, stdout=out, stderr=err, timeout=600,
                                      env={"PATH": os.environ.get("PATH", ""), "LANG": "C.UTF-8"})
            receipt["command"]["exit_code"] = proc.returncode
        except subprocess.TimeoutExpired:
            receipt["command"]["timed_out"] = True
            raise RuntimeError("Actual reconciliation exceeded 600 seconds")
        finally:
            receipt["command"]["elapsed_seconds"] = round(time.monotonic() - started, 3)
            for name in ["reconcile.stdout", "reconcile.stderr"]:
                receipt[name] = file_binding(root / name)
        report_raw = (output / "reconciliation.json").read_bytes()
        report = checker["strict_json"](report_raw)
        need(proc.returncode == 0 and report.get("success") is True and
             report.get("status") == "PASSED_FULL_RECONCILIATION" and
             report.get("full_artifact_authentication") is True, "Actual full-artifact reconciliation failed")
        receipt["pinned_inputs_after"] = {name: file_binding(root / name) for name in pinned_before}
        need(receipt["pinned_inputs_after"] == pinned_before, "Pinned collector/request changed")
        for record in receipt["retrievals"]:
            if "sha256" in record:
                need(file_binding(root / record["path"]) ==
                     {"bytes": record["bytes"], "sha256": record["sha256"]}, "Downloaded input changed")
        receipt["success"] = True
    except Exception as error:
        # Exception messages generated here contain no bearer token or signed download URL.
        receipt["errors"].append({"type": type(error).__name__, "message":
                                  str(error) if isinstance(error, (RuntimeError, ValueError)) else type(error).__name__})
    finally:
        receipt["completed_at"] = now()
        receipt["files"] = [{"path": str(p.relative_to(root)), **file_binding(p)}
                            for p in sorted(root.rglob("*")) if p.is_file()]
        raw = (json.dumps(receipt, indent=2) + "\n").encode()
        (root / "collection.json").write_bytes(raw)
        print("QX4D_COLLECTION_BINDING " + json.dumps({"bytes": len(raw), "sha256": sha(raw)}), flush=True)
        print("QX4D_COLLECTION_JSON_BEGIN", flush=True)
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        print("QX4D_COLLECTION_JSON_END", flush=True)
        report_path = root / "reconciled/reconciliation.json"
        if report_path.is_file():
            raw = report_path.read_bytes()
            print("QX4D_RECONCILIATION_BINDING " + json.dumps({"bytes": len(raw), "sha256": sha(raw)}), flush=True)
            print("QX4D_RECONCILIATION_JSON_BEGIN", flush=True)
            sys.stdout.buffer.write(raw)
            sys.stdout.buffer.flush()
            print("QX4D_RECONCILIATION_JSON_END", flush=True)
    return 0 if receipt["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
