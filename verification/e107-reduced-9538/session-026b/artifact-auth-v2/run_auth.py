#!/usr/bin/env python3
"""Read-only hosted authentication of one exact successful E107 root run.

Only the reviewed local reader is executed. Downloaded ZIPs are passive data.
The GitHub credential is sent only to api.github.com, never a redirect target.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "tharunekam/math-work"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
PACKET = "verification/e107-reduced-9538/session-026b/artifact-auth-v2"
AUTH_WORKFLOW = ".github/workflows/e107-root-artifact-auth-026b.yml"
TARGET = {
    "repository": REPOSITORY, "run_id": 49248379289, "run_attempt": 1,
    "job_id": 151511960620, "head_sha": "6e3d55980085991e7a32fd478e690f8e9ffee5ed",
    "workflow_id": 453208432,
    "workflow_path": ".github/workflows/e107-root-group-integration-1754.yml",
    "source_head": "02debd1b82682de8c110cbc7f93986bebf99f1ac",
}
ARTIFACTS = {
    "text": {"id": 16733550793, "name": "e107-root-group-text-1754-49248379289-1",
             "bytes": 7672944,
             "sha256": "135cc67b3073aa763adb04daf184a4074bc059e74710b6ce4d5e3dc539420781"},
    "full": {"id": 16732672604, "name": "e107-root-group-full-1754-49248379289-1",
             "bytes": 559709559,
             "sha256": "6883ad2d0b7a3cc61f8dfd761fd98829ddcce4e833e601578514c2fb78b43b0d"},
}
READER = {"bytes": 44550, "sha256": "807d477d2f6554d0bdc3da3a963873e570b26dc29ff64533a9a03f53fd97adfc",
          "git_blob": "310dde1b682f862f21e9fa5f519db8713a6ac1ab"}
SERIALIZER = {"bytes": 29583, "sha256": "a78bb4583a9746dea78570c1885500356da9bd1ecebdcb199645cf42709d890d",
              "git_blob": "be31567876a7965f01e6ff17f19709298b70caa8"}
LIMITS = {"metadata_seconds": 120, "download_seconds": 900, "reader_seconds": 1800,
          "maximum_small_output_bytes": 67108864, "chunk_bytes": 1048576}
FINAL_STATUS = "AUTHENTICATED_FULL_NATIVE_Q1_Q2_AND_REGISTERED_H2"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def read_json(path):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(Path(path).read_bytes(), object_pairs_hook=pairs)


def save_json(path, value):
    with Path(path).open("x") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def file_sha(path):
    digest = hashlib.sha256()
    size = 0
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
            size += len(block)
    return {"bytes": size, "sha256": digest.hexdigest()}


def validate_request(request, allow_disabled=False):
    need(request["schema"] == "e107-hosted-full-artifact-auth-v2", "Wrong request schema")
    need(request["session_id"] == "sess-20261214-0607-026b", "Wrong owner session")
    need(request["target"] == TARGET and request["artifacts"] == ARTIFACTS, "Unreviewed target or artifacts")
    need(request["code"]["authenticate_root_gate_v2.py"] == READER, "Unreviewed reader")
    need(request["code"]["lean-module.cpp"] == SERIALIZER, "Unreviewed serializer")
    need(request["limits"] == LIMITS, "Unreviewed execution limits")
    need(request["permissions"] == {"contents": "read", "actions": "read"}, "Unreviewed permissions")
    need(request["execution"] == {"fresh_lean_execution": False, "git_ref_mutation": False,
         "artifact_code_execution": False, "full_zip_required": True,
         "reader_require_pass": True, "job_log_downloaded": False}, "Unreviewed execution policy")
    need(request["packet_binding"] == "ACTIVATING_WORKFLOW_PINS_IMMUTABLE_PACKET_COMMIT_AND_REQUEST_SHA256",
         "Unbound packet policy")
    if not allow_disabled:
        need(request["enabled"] is True and request["status"] == "READY_AFTER_NATIVE_SUCCESS",
             "Authentication request is disabled or unbound")
    else:
        need((request["enabled"] is False and request["status"] == "DISABLED_PENDING_IMMUTABLE_PACKET_FREEZE")
             or (request["enabled"] is True and request["status"] == "READY_AFTER_NATIVE_SUCCESS"),
             "Invalid request state")


def validate_metadata(run, attempt, jobs, artifacts):
    for value in (run, attempt):
        need(value["id"] == TARGET["run_id"] and value["run_attempt"] == 1
             and value["head_sha"] == TARGET["head_sha"] and value["workflow_id"] == TARGET["workflow_id"]
             and value["path"] == TARGET["workflow_path"] and value["repository"]["full_name"] == REPOSITORY
             and value["event"] == "push" and value["status"] == "completed" and value["conclusion"] == "success",
             "Target run is not the exact successful terminal attempt")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Incomplete or unexpected jobs inventory")
    job = jobs["jobs"][0]
    need(job["id"] == TARGET["job_id"] and job["run_id"] == TARGET["run_id"]
         and job["head_sha"] == TARGET["head_sha"] and job["name"] == "registered-h2"
         and job["status"] == "completed" and job["conclusion"] == "success", "Wrong terminal job")
    need(artifacts["total_count"] == len(artifacts["artifacts"]), "Incomplete artifacts inventory")
    selected = {}
    for kind, expected in ARTIFACTS.items():
        found = [a for a in artifacts["artifacts"] if a["name"] == expected["name"]]
        need(len(found) == 1, "Missing or duplicate exact artifact name")
        value = found[0]
        need(value["id"] == expected["id"] and value["size_in_bytes"] == expected["bytes"]
             and value["digest"] == "sha256:" + expected["sha256"] and value["expired"] is False
             and value["workflow_run"]["id"] == TARGET["run_id"]
             and value["workflow_run"]["head_sha"] == TARGET["head_sha"], "Artifact identity differs")
        selected[kind] = value
    return selected


def validate_full_report(value):
    need(value.get("complete") is True and value.get("failure") is None and value.get("status") == FINAL_STATUS
         and value.get("full_binary_payloads_authenticated") is True
         and value.get("original_zip_bytes_authenticated") is True, "Reader did not authenticate the complete full artifact")
    need(value["authenticator"] == READER and value["fresh_lean_execution"] is False
         and value["remote_mutation"] is False and value["upstream_official_acceptance"] is False,
         "Reader identity or acceptance boundary differs")
    github = value["github"]
    need(github["run_id"] == TARGET["run_id"] and github["job_id"] == TARGET["job_id"]
         and github["workflow_id"] == TARGET["workflow_id"] and github["head_sha"] == TARGET["head_sha"]
         and github["run_conclusion"] == github["job_conclusion"] == "success", "Reader target identity differs")
    full = value["full_artifact"]
    need(all(full[key] == ARTIFACTS["full"][key] for key in ["id", "bytes", "sha256"]),
         "Reader full artifact identity differs")


class Recorder:
    def __init__(self, output, report):
        self.output, self.report = output, report

    def run(self, label, argv, cwd, env, timeout):
        need(re.fullmatch(r"[a-z0-9-]+", label) is not None, "Unsafe command label")
        out = self.output / (label + ".stdout")
        err = self.output / (label + ".stderr")
        started = time.monotonic()
        item = {"label": label, "argv": argv, "cwd": str(cwd), "timeout_seconds": timeout,
                "completed": False, "exit_code": None, "timed_out": False,
                "stdout": out.name, "stderr": err.name}
        self.report["commands"].append(item)
        with out.open("xb") as stdout, err.open("xb") as stderr:
            process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=stdout, stderr=stderr, start_new_session=True)
            try:
                item["exit_code"] = process.wait(timeout=timeout)
                item["completed"] = True
            except subprocess.TimeoutExpired:
                item["timed_out"] = True
                os.killpg(process.pid, signal.SIGKILL)
                item["exit_code"] = process.wait()
        item["seconds"] = time.monotonic() - started
        item["stdout_identity"] = file_sha(out)
        item["stderr_identity"] = file_sha(err)
        save_json(self.output / (label + ".command.json"), item)
        need(item["completed"] and item["exit_code"] == 0 and not item["timed_out"], "Command failed: " + label)
        need(out.stat().st_size + err.stat().st_size <= LIMITS["maximum_small_output_bytes"], "Command output too large")
        return out


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def require_https(url):
    parsed = urllib.parse.urlsplit(url)
    need(parsed.scheme == "https" and bool(parsed.hostname) and parsed.username is None
         and parsed.password is None and parsed.port in (None, 443) and not parsed.fragment,
         "Artifact transport must remain credential-free HTTPS")


class HTTPSOnlyRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        require_https(newurl)
        need(not request.has_header("Authorization"), "Unexpected redirect credential")
        return super().redirect_request(request, fp, code, message, headers, newurl)


def download_artifact(kind, token, destination, output):
    expected = ARTIFACTS[kind]
    api = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + str(expected["id"]) + "/zip"
    receipt = {"kind": kind, "expected": expected, "api_host": "api.github.com", "api_path": urllib.parse.urlsplit(api).path,
               "credentials_forwarded_to_download": False, "complete": False, "failure": None}
    started = time.monotonic()
    try:
        request = urllib.request.Request(api, headers={"Authorization": "Bearer " + token,
            "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "e107-read-only-full-auth-026b", "Accept-Encoding": "identity"})
        try:
            response = urllib.request.build_opener(NoRedirect()).open(request, timeout=120)
        except urllib.error.HTTPError as response:
            try:
                need(response.code == 302, "Artifact API did not return the required redirect")
                location = response.headers.get("Location")
                need(isinstance(location, str), "Artifact API omitted its download location")
                require_https(location)
                receipt["api_status"] = response.code
                receipt["location_sha256"] = hashlib.sha256(location.encode()).hexdigest()
            finally:
                response.close()
        else:
            response.close()
            raise ValueError("Artifact API unexpectedly returned a direct payload")
        # A new opener and Request have no Authorization, cookies, or API token.
        fresh = urllib.request.Request(location, headers={"User-Agent": "e107-read-only-full-auth-026b", "Accept-Encoding": "identity"})
        digest = hashlib.sha256()
        count = 0
        with urllib.request.build_opener(HTTPSOnlyRedirect()).open(fresh, timeout=90) as body, destination.open("xb") as stream:
            require_https(body.geturl())
            need(body.status == 200 and body.headers.get("Content-Encoding", "identity").lower() == "identity",
                 "Unexpected artifact response status or encoding")
            need(body.headers.get("Content-Length") == str(expected["bytes"]), "Artifact Content-Length differs")
            while True:
                need(time.monotonic() - started <= LIMITS["download_seconds"], "Artifact download deadline exceeded")
                chunk = body.read(min(LIMITS["chunk_bytes"], expected["bytes"] - count + 1))
                if not chunk:
                    break
                count += len(chunk)
                need(count <= expected["bytes"], "Artifact response has extra bytes")
                digest.update(chunk)
                stream.write(chunk)
        receipt["observed"] = {"bytes": count, "sha256": digest.hexdigest()}
        need(receipt["observed"] == {key: expected[key] for key in ["bytes", "sha256"]}, "Artifact size or complete SHA256 differs")
        receipt["complete"] = True
    except Exception as error:
        # Neither exception URLs nor the signed Location may enter retained data.
        receipt["failure"] = "Artifact transfer rejected (" + type(error).__name__ + ")"
        raise ValueError(receipt["failure"]) from None
    finally:
        receipt["seconds"] = time.monotonic() - started
        save_json(output / ("download-" + kind + ".json"), receipt)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["packet-dir", "packet-repo", "repo", "source-repo", "output", "downloads"]:
        parser.add_argument("--" + name, required=True, type=Path)
    for name in ["packet-commit", "request-sha256", "driver-sha256"]:
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    need(not args.output.exists() and not args.downloads.exists(), "Output or download directory already exists")
    args.output.mkdir(parents=True)
    args.downloads.mkdir(parents=True)
    report = {"schema": "e107-hosted-full-auth-execution-v2", "complete": False, "status": "FAILED_OR_INCOMPLETE",
              "failure": None, "commands": [], "fresh_lean_execution": False, "git_ref_mutation": False,
              "artifact_code_execution": False, "target": TARGET, "packet_commit": args.packet_commit,
              "request_sha256": args.request_sha256, "job_log_downloaded": False}
    recorder = Recorder(args.output, report)
    code = 1
    try:
        need(re.fullmatch(r"[0-9a-f]{40}", args.packet_commit) is not None, "Unbound immutable packet commit")
        need(all(re.fullmatch(r"[0-9a-f]{64}", value) for value in [args.request_sha256, args.driver_sha256]), "Unbound code digest")
        packet = args.packet_dir.resolve()
        need(packet == args.packet_repo.resolve() / PACKET, "Unexpected packet directory")
        request_raw = (packet / "request.json").read_bytes()
        need(hashlib.sha256(request_raw).hexdigest() == args.request_sha256, "Request bytes differ from activating workflow")
        request = read_json(packet / "request.json")
        validate_request(request)
        identities = {name: identity((packet / name).read_bytes()) for name in request["code"]}
        need(identities == request["code"] and identities["run_auth.py"]["sha256"] == args.driver_sha256,
             "Packet code differs from reviewed bytes")
        need(Path(__file__).resolve() == packet / "run_auth.py", "Wrong executing driver path")
        (args.output / "reviewed-source").mkdir()
        for name in list(request["code"]) + ["request.json"]:
            need(re.fullmatch(r"[A-Za-z0-9_.-]+", name) is not None, "Unsafe source basename")
            shutil.copyfile(packet / name, args.output / "reviewed-source" / name)
        report["code"] = identities
        context_keys = ["GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
                        "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_REF"]
        context = {key: os.environ.get(key) for key in context_keys}
        save_json(args.output / "auth-run-context.json", context)
        need(context["GITHUB_REPOSITORY"] == REPOSITORY and context["GITHUB_EVENT_NAME"] == "push"
             and context["GITHUB_REF"] == "refs/heads/" + BRANCH
             and context["GITHUB_WORKFLOW_REF"] == REPOSITORY + "/" + AUTH_WORKFLOW + "@refs/heads/" + BRANCH
             and re.fullmatch(r"[0-9a-f]{40}", context["GITHUB_WORKFLOW_SHA"] or "") is not None,
             "Unexpected authentication workflow context")
        safe_env = {k: v for k, v in os.environ.items() if k not in ["GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN"]
                    and not k.startswith("GIT_")}
        safe_env.update({"GIT_TERMINAL_PROMPT": "0", "GIT_NO_LAZY_FETCH": "1"})
        for label, repo, expected in [("packet-head", args.packet_repo, args.packet_commit),
                                      ("native-head", args.repo, TARGET["head_sha"]),
                                      ("source-head", args.source_repo, TARGET["source_head"])]:
            result = recorder.run(label, ["git", "-C", str(repo.resolve()), "rev-parse", "HEAD"], packet, safe_env, 120)
            need(result.read_text().strip() == expected, "Immutable checkout HEAD differs")
        source_objects = args.source_repo.resolve() / ".git" / "objects"
        need(source_objects.is_dir() and not source_objects.is_symlink(), "Missing genuine source Git objects")
        reader_env = dict(safe_env, GIT_ALTERNATE_OBJECT_DIRECTORIES=str(source_objects))
        token = os.environ.get("GH_TOKEN", "")
        need(bool(token), "Missing read-only GitHub token")
        api_env = dict(safe_env, GH_TOKEN=token, GH_HOST="github.com")
        endpoints = {
            "run": "actions/runs/" + str(TARGET["run_id"]),
            "attempt": "actions/runs/" + str(TARGET["run_id"]) + "/attempts/1",
            "jobs": "actions/runs/" + str(TARGET["run_id"]) + "/attempts/1/jobs?per_page=100",
            "artifacts": "actions/runs/" + str(TARGET["run_id"]) + "/artifacts?per_page=100",
            "executing-workflow": "contents/" + AUTH_WORKFLOW + "?ref=" + context["GITHUB_WORKFLOW_SHA"],
        }
        metadata = {}
        for name, suffix in endpoints.items():
            argv = ["gh", "api", "--hostname", "github.com", "--method", "GET", "-H", "Accept: application/vnd.github+json",
                    "-H", "X-GitHub-Api-Version: 2022-11-28", "repos/" + REPOSITORY + "/" + suffix]
            path = recorder.run("api-" + name, argv, packet, api_env, LIMITS["metadata_seconds"])
            metadata[name] = read_json(path)
        selected = validate_metadata(metadata["run"], metadata["attempt"], metadata["jobs"], metadata["artifacts"])
        workflow_meta = metadata["executing-workflow"]
        need(workflow_meta["encoding"] == "base64" and workflow_meta["path"] == AUTH_WORKFLOW, "Wrong executing workflow response")
        workflow_raw = base64.b64decode("".join(workflow_meta["content"].split()), validate=True)
        expected_workflow = (packet / "workflow.inert.yml").read_bytes().replace(b"__AUTH_PACKET_COMMIT__", args.packet_commit.encode())
        expected_workflow = expected_workflow.replace(b"__AUTH_REQUEST_SHA256__", args.request_sha256.encode())
        need(workflow_raw == expected_workflow and identity(workflow_raw)["git_blob"] == workflow_meta["sha"],
             "Executing workflow differs from reviewed immutable template")
        (args.output / "executed-workflow.yml").write_bytes(workflow_raw)
        report["selected_artifacts"] = selected
        for kind in ["text", "full"]:
            download_artifact(kind, token, args.downloads / (kind + ".zip"), args.output)
        argv = [sys.executable, "-I", str(packet / "authenticate_root_gate_v2.py"),
                "--text-zip", str(args.downloads / "text.zip"), "--full-zip", str(args.downloads / "full.zip"),
                "--run-json", str(args.output / "api-run.stdout"), "--jobs-json", str(args.output / "api-jobs.stdout"),
                "--artifacts-json", str(args.output / "api-artifacts.stdout"), "--repo", str(args.repo.resolve()),
                "--serializer-source", str(packet / "lean-module.cpp"),
                "--output", str(args.output / "authentication.json"), "--require-pass"]
        recorder.run("authenticate-full", argv, packet, reader_env, LIMITS["reader_seconds"])
        result = read_json(args.output / "authentication.json")
        validate_full_report(result)
        need({name: identity((packet / name).read_bytes()) for name in request["code"]} == identities,
             "Reviewed code changed during authentication")
        need((packet / "request.json").read_bytes() == request_raw, "Request changed during authentication")
        report["reader_report"] = identity((args.output / "authentication.json").read_bytes())
        report["complete"] = True
        report["status"] = FINAL_STATUS
        code = 0
    except Exception as error:
        report["failure"] = str(error)
    finally:
        save_json(args.output / "execution.json", report)
        files = []
        total = 0
        for path in sorted(args.output.rglob("*")):
            if path.is_file():
                ident = file_sha(path)
                total += ident["bytes"]
                files.append({"path": str(path.relative_to(args.output)), **ident})
        save_json(args.output / "small-artifact-manifest.json", {"total_bytes": total, "files": files,
                  "downloaded_zips_included": False, "artifact_payload_code_executed": False})
        if total > LIMITS["maximum_small_output_bytes"]:
            code = 1
    print(json.dumps({key: report[key] for key in ["complete", "status", "failure"]}, sort_keys=True))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
