#!/usr/bin/env python3
"""Read one actual E107 artifact and run its frozen Python-only authenticator."""
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "tharunekam/math-work"
PROOF = {
    "run_id": 49248379289, "attempt": 1, "job_id": 151511960620,
    "workflow_id": 453208432,
    "head_sha": "6e3d55980085991e7a32fd478e690f8e9ffee5ed",
    "head_branch": "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2",
    "workflow_path": ".github/workflows/e107-root-group-integration-1754.yml",
    "artifact_name": "e107-root-group-full-1754-49248379289-1",
}
POLICY = "PYTHON_ONLY_AUTHENTICATION_OF_ACTUAL_EXISTING_ARTIFACT_NO_LEAN_NO_RUNTIME_BOOTSTRAP_NO_PROOF_JOB"
MiB = 1024 * 1024


def require(value, label):
    if not value:
        raise ValueError(label)


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fields(spec):
    return {k: spec[k] for k in ("bytes", "sha256", "git_blob")}


def relative(value):
    p = PurePosixPath(value)
    require(bool(value) and not p.is_absolute() and ".." not in p.parts
            and "\\" not in value and "\0" not in value, "Unsafe relative path")
    return p


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--work-dir", required=True, type=Path)
    args = parser.parse_args()
    args.work_dir.mkdir(parents=True, exist_ok=False)
    evidence = args.work_dir / "evidence"
    evidence.mkdir()
    inputs = args.work_dir / "inputs"
    inputs.mkdir()
    started = time.monotonic()
    report = {
        "schema": "e107-root-artifact-hosted-authentication-v1",
        "complete": False, "artifact_authentication_succeeded": False,
        "new_lean_execution": False, "runtime_bootstrap_executed": False,
        "proof_job_launched": False, "publication_performed": False,
        "upstream_official_checked": False, "failure": None,
        "started_at_utc": datetime.now(timezone.utc).isoformat(),
        "python": sys.version, "proof": PROOF,
        "authentication_run": {k: os.environ.get(k) for k in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
            "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA")},
        "source_fetches": [],
    }
    result_code = 1
    try:
        controls = args.request.resolve().parent
        for name in ("request.json", "audit_artifact.py", "hosted-run.py", "workflow.yml"):
            data = (controls / name).read_bytes()
            destination = evidence / "executed-controls" / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            report.setdefault("controls", {})[name] = identity(data)
        request = json.loads(args.request.read_bytes())
        require(request["schema"] == "e107-root-artifact-auth-hosted-request-v1"
                and request["enabled"] is True, "Authentication request is disabled")
        require(request["repository"] == REPOSITORY and request["proof"] == PROOF
                and request["execution_policy"] == POLICY, "Unexpected proof identity or execution policy")
        require(request["limits"] == {"maximum_artifact_bytes": 1073741824,
                "reader_timeout_seconds": 1800, "minimum_extra_free_bytes": 268435456},
                "Unexpected authentication limits")
        require(request["reader"]["path"] == "audit_artifact.py"
                and identity((controls / "audit_artifact.py").read_bytes()) == fields(request["reader"]),
                "Frozen independent reader identity mismatch")
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Unexpected authentication repository")
        token = os.environ.get("GH_TOKEN", "")
        require(bool(token), "Missing GitHub read token")
        api = "https://api.github.com/repos/" + REPOSITORY
        headers = {"Authorization": "Bearer " + token,
                   "Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "e107-artifact-auth-1754"}

        def api_json(route, output):
            req = urllib.request.Request(api + route, headers=headers)
            try:
                with urllib.request.urlopen(req, timeout=120) as response:
                    data = response.read(16 * MiB + 1)
            except urllib.error.HTTPError as error:
                raise RuntimeError("GitHub metadata request failed with HTTP " + str(error.code)) from None
            require(len(data) <= 16 * MiB, "API response exceeded bound")
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(data)
            return json.loads(data)

        metadata = evidence / "actual-proof-api"
        run = api_json(f"/actions/runs/{PROOF['run_id']}/attempts/{PROOF['attempt']}", metadata / "run.json")
        jobs = api_json(f"/actions/runs/{PROOF['run_id']}/attempts/{PROOF['attempt']}/jobs?per_page=100", metadata / "jobs.json")
        artifacts = api_json(f"/actions/runs/{PROOF['run_id']}/artifacts?per_page=100", metadata / "artifacts.json")
        require(run["id"] == PROOF["run_id"] and run["run_attempt"] == PROOF["attempt"]
                and run["head_sha"] == PROOF["head_sha"] and run["workflow_id"] == PROOF["workflow_id"]
                and run["repository"]["full_name"] == REPOSITORY and run["status"] == "completed"
                and run["conclusion"] == "success", "Bound proof run has not completed successfully")
        require(jobs["total_count"] <= 100 and artifacts["total_count"] <= 100,
                "Metadata exceeds the explicitly fetched page")
        selected_jobs = [j for j in jobs["jobs"] if j["id"] == PROOF["job_id"]]
        require(len(selected_jobs) == 1, "Bound proof job is absent or duplicated")
        job = selected_jobs[0]
        require(job["run_id"] == PROOF["run_id"] and job["run_attempt"] == PROOF["attempt"]
                and job["head_sha"] == PROOF["head_sha"] and job["status"] == "completed"
                and job["conclusion"] == "success", "Bound proof job is not successful")
        bound = request["artifact"]
        require(isinstance(bound, dict) and set(bound) == {"id", "bytes", "sha256", "name"},
                "Actual original artifact has not been bound")
        require(isinstance(bound["id"], int) and bound["id"] > 0
                and 0 < bound["bytes"] <= request["limits"]["maximum_artifact_bytes"]
                and re.fullmatch(r"[0-9a-f]{64}", bound["sha256"])
                and bound["name"] == PROOF["artifact_name"], "Invalid original artifact binding")
        selected = [a for a in artifacts["artifacts"] if a["id"] == bound["id"]]
        require(len(selected) == 1, "Bound original artifact not present in actual run")
        artifact = selected[0]
        require(artifact["name"] == bound["name"] and artifact["size_in_bytes"] == bound["bytes"]
                and artifact["digest"] == "sha256:" + bound["sha256"] and artifact["expired"] is False
                and artifact["workflow_run"]["id"] == PROOF["run_id"]
                and artifact["workflow_run"]["head_sha"] == PROOF["head_sha"],
                "Original artifact API identity mismatch")
        write_json(metadata / "artifact.json", artifact)
        report["artifact"] = bound
        sources = inputs / "sources"
        sources.mkdir()
        destinations = set()
        require(len(request["sources"]) == 24, "Expected eighteen controls/reports and six closure sources")
        for index, spec in enumerate(request["sources"]):
            destination = relative(spec["destination"])
            require(str(destination) not in destinations, "Duplicate independent source destination")
            destinations.add(str(destination))
            path = relative(spec["repository_path"])
            require(re.fullmatch(r"[0-9a-f]{40}", spec["commit"]), "Source ref is not immutable")
            route = "/contents/" + urllib.parse.quote(str(path), safe="/") + "?ref=" + spec["commit"]
            raw_path = evidence / "source-api" / f"{index:02d}.json"
            obj = api_json(route, raw_path)
            require(obj["type"] == "file" and obj["encoding"] == "base64"
                    and obj["sha"] == spec["git_blob"], "Immutable source GitHub blob mismatch")
            data = base64.b64decode(obj["content"])
            require(identity(data) == fields(spec), "Immutable source byte identity mismatch")
            output = sources.joinpath(*destination.parts)
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(data)
            report["source_fetches"].append(dict(spec, api_response=identity(raw_path.read_bytes())))
        need_free = 2 * bound["bytes"] + request["limits"]["minimum_extra_free_bytes"]
        require(shutil.disk_usage(args.work_dir).free >= need_free, "Insufficient host disk for bounded artifact reading")
        archive = inputs / "original-proof.zip"
        download_request = urllib.request.Request(api + f"/actions/artifacts/{bound['id']}/zip", headers=headers)
        try:
            urllib.request.build_opener(NoRedirect()).open(download_request, timeout=120)
            raise RuntimeError("Artifact endpoint did not provide its expected signed redirect")
        except urllib.error.HTTPError as redirect:
            require(redirect.code in (301, 302, 303, 307, 308), "Artifact redirect request failed")
            location = redirect.headers.get("Location", "")
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and bool(parsed.hostname) and parsed.username is None,
                "Artifact redirect is not a valid HTTPS capability")
        digest, total = hashlib.sha256(), 0
        try:
            # Deliberately omit GitHub Authorization from the signed artifact request.
            with urllib.request.urlopen(urllib.request.Request(location), timeout=120) as response, archive.open("wb") as output:
                for block in iter(lambda: response.read(MiB), b""):
                    total += len(block)
                    require(total <= bound["bytes"], "Artifact transfer exceeded bound")
                    digest.update(block)
                    output.write(block)
        except urllib.error.HTTPError as error:
            raise RuntimeError("Artifact transfer failed with HTTP " + str(error.code)) from None
        except urllib.error.URLError:
            raise RuntimeError("Artifact transfer failed before completion") from None
        require(total == bound["bytes"] and digest.hexdigest() == bound["sha256"],
                "Complete original artifact transfer identity mismatch")
        report["download"] = {"bytes": total, "sha256": digest.hexdigest(),
                              "github_token_forwarded_to_artifact_host": False}
        command = [sys.executable, str(controls / "audit_artifact.py"), str(archive),
                   "--metadata", str(metadata), "--sources", str(sources),
                   "--report", str(evidence / "independent-audit.json"),
                   "--text-output", str(evidence / "authenticated-text")]
        command_started = time.monotonic()
        execution = {"argv": command, "cwd": str(args.work_dir.resolve()), "completed": False,
                     "started_at_utc": datetime.now(timezone.utc).isoformat(), "exit_code": None}
        try:
            process = subprocess.run(command, cwd=args.work_dir, capture_output=True,
                                     timeout=request["limits"]["reader_timeout_seconds"], check=False)
            execution.update(completed=True, exit_code=process.returncode)
            stdout, stderr = process.stdout, process.stderr
        except subprocess.TimeoutExpired as error:
            stdout, stderr = error.stdout or b"", error.stderr or b""
        for kind, data in (("stdout", stdout), ("stderr", stderr)):
            (evidence / ("reader." + kind)).write_bytes(data)
            execution[kind] = identity(data)
        execution["seconds"] = time.monotonic() - command_started
        write_json(evidence / "reader-command.json", execution)
        report["reader_execution"] = execution
        require(execution["completed"] and execution["exit_code"] == 0,
                "Independent reader did not accept the actual artifact")
        accepted = json.loads((evidence / "independent-audit.json").read_bytes())
        require(accepted["complete"] is True and accepted["registered_H2_native_proved"] is True
                and accepted["run_id"] == PROOF["run_id"] and accepted["head_sha"] == PROOF["head_sha"]
                and accepted["new_lean_execution"] is False and accepted["upstream_official_checked"] is False,
                "Independent reader report is not the required actual native result")
        report.update(complete=True, artifact_authentication_succeeded=True,
                      independent_audit=identity((evidence / "independent-audit.json").read_bytes()),
                      status="AUTHENTICATED_ORIGINAL_NATIVE_H2_NO_UPSTREAM_ACCEPTANCE")
        result_code = 0
    except Exception as error:
        report["status"] = "REFUSED_OR_INCOMPLETE"
        report["failure"] = type(error).__name__ + ": " + str(error)
    finally:
        report["seconds"] = time.monotonic() - started
        write_json(evidence / "hosted-authentication.json", report)
        print(json.dumps({k: report[k] for k in ("complete", "status", "failure")}, sort_keys=True))
    return result_code


if __name__ == "__main__":
    raise SystemExit(main())
