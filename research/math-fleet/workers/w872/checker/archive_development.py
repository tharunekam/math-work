"""Create a single immutable worker receipt from a successful Actions artifact."""

import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
from urllib.parse import quote
from zipfile import ZipFile


REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w872"
WORKFLOW = ".github/workflows/w872-development.yml"
WORKER = "research/math-fleet/workers/w872"
REQUEST = WORKER + "/checker/development-request.json"
DRIVER = "research/math-fleet/workers/w34/checker/check_development.py"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def gh(*args, body=None):
    return subprocess.run(["gh", "api", *args], input=body, capture_output=True)


def read_api(endpoint):
    result = gh("repos/" + REPO + "/" + endpoint)
    if result.returncode:
        raise RuntimeError(result.stderr.decode())
    return result.stdout


def verify_zip(payload, run_id, attempt, head):
    with ZipFile(io.BytesIO(payload)) as archive:
        # Never execute or extract artifact members in the write-enabled job.
        require(len(archive.namelist()) == len(set(archive.namelist())), "duplicate archive member")
        receipt = json.loads(archive.read("development-receipt.json"))
        require(receipt["official_checked"] is False and receipt["status"] == "development_passed"
                and receipt["scope"] == "development_modules", "not a passing development receipt")
        require(str(receipt["run_id"]) == str(run_id) and str(receipt["run_attempt"]) == str(attempt)
                and receipt["evidence_commit"] == head, "receipt run or commit mismatch")
        require(archive.read("checker.exit").strip() == b"0", "checker exit was not zero")
        require(archive.read("worker-commit.txt").decode().strip() == head
                and archive.read("formal-commit.txt").decode().strip() == FORMAL
                and receipt["runtime"]["formal_commit"] == FORMAL
                and receipt["runtime"]["manifest_sha256"] == MANIFEST, "runtime or checkout mismatch")
        version = archive.read("lean-version.txt").decode().strip()
        require(version == receipt["lean_version"] and "version 4.33.1," in version and LEAN in version,
                "Lean version mismatch")
        request = Path(REQUEST).read_bytes()
        driver = Path(DRIVER).read_bytes()
        require(archive.read("request.json") == request and receipt["request_sha256"] == sha256(request)
                and archive.read("check_development.py") == driver and receipt["driver_sha256"] == sha256(driver),
                "request or driver differs from the checked commit")
        specs = json.loads(request)["modules"]
        rows = receipt["modules"]
        require(len(specs) == len(rows) > 0, "incomplete module list")
        for spec, row in zip(specs, rows):
            require(all(row[k] == spec[k] for k in ("module", "source", "sha256"))
                    and row["status"] == "compiled_and_audited" and row["compile_exit"] == 0
                    and set(row["axioms"]) == set(spec["declarations"]), "module or declaration mismatch")
        command = archive.read("checker-command.txt").decode().strip()
        args = shlex.split(command)
        require(len(args) == 12 and Path(args[5]).is_absolute() and Path(args[5]).name == "evidence",
                "unexpected checker arguments")
        workspace = Path(args[5]).parent
        require(args == ["lake", "env", "python3", str(workspace / "evidence" / DRIVER),
                         "--evidence", str(workspace / "evidence"), "--formal", str(workspace / "formal"),
                         "--request", REQUEST, "--results", str(workspace / "results")],
                "unexpected checker command")
        return {"official_checked": False, "status": receipt["status"], "exit_code": 0,
                "checker_command": command, "lean_version": version}


def create_receipt(path, payload, metadata):
    endpoint = f"repos/{REPO}/contents/{path}"
    message = "Erdos241: archive verified W872 development receipt\n\n" + json.dumps(metadata, sort_keys=True)
    # Omitting the existing blob SHA makes this a create-only request.
    body = json.dumps({"branch": BRANCH, "message": message,
                       "content": base64.b64encode(payload).decode()}).encode()
    for _ in range(3):
        created = gh("-X", "PUT", endpoint, "--input", "-", body=body)
        if created.returncode == 0:
            return
        existing = gh("-H", "Accept: application/vnd.github.raw+json",
                      endpoint + "?ref=" + quote(BRANCH, safe=""))
        if existing.returncode == 0:
            require(existing.stdout == payload, "conflicting immutable receipt at " + path)
            return
        # A concurrent branch update can race the create while the path is still absent.
        if b"HTTP 409" not in created.stderr or b"HTTP 404" not in existing.stderr:
            break
    raise RuntimeError(created.stderr.decode())


def main():
    env = os.environ
    require(env["GITHUB_REPOSITORY"] == REPO and env["GITHUB_REF"] == "refs/heads/" + BRANCH
            and env["GITHUB_EVENT_NAME"] == "push", "unexpected repository, branch or event")
    head = env["GITHUB_SHA"]
    require(re.fullmatch(r"[0-9a-f]{40}", head), "invalid checkout SHA")
    run_id, artifact_id, current_attempt = (int(env[name]) for name in
        ("GITHUB_RUN_ID", "W872_ARTIFACT_ID", "GITHUB_RUN_ATTEMPT"))
    require(min(run_id, artifact_id, current_attempt) > 0, "invalid Actions identifier")
    run = json.loads(read_api(f"actions/runs/{run_id}"))
    require(run["id"] == run_id and run["path"] == WORKFLOW and run["event"] == "push"
            and run["head_sha"] == head and run["head_branch"] == BRANCH
            and run["repository"]["full_name"] == REPO, "workflow provenance mismatch")
    artifact = json.loads(read_api(f"actions/artifacts/{artifact_id}"))
    source = artifact["workflow_run"]
    name = re.fullmatch(rf"w872-development-{head}-([1-9][0-9]*)", artifact["name"])
    require(name and artifact["id"] == artifact_id and artifact["expired"] is False
            and source["id"] == run_id and source["head_sha"] == head and source["head_branch"] == BRANCH
            and source["head_repository_id"] == source["repository_id"] == run["repository"]["id"],
            "artifact provenance mismatch")
    attempt = int(name[1])
    require(attempt <= current_attempt, "artifact was produced by a later attempt")
    payload = read_api(f"actions/artifacts/{artifact_id}/zip")
    digest = sha256(payload)
    require(artifact["digest"] == "sha256:" + digest, "artifact API SHA-256 mismatch")
    metadata = verify_zip(payload, run_id, attempt, head)
    metadata.update(run_id=run_id, run_attempt=attempt, source_commit=head,
                    artifact_id=artifact_id, zip_sha256=digest)
    path = f"{WORKER}/receipts/development/run-{run_id}/attempt-{attempt}/original-artifact.zip"
    create_receipt(path, payload, metadata)
    print(path, json.dumps(metadata, sort_keys=True))


if __name__ == "__main__":
    main()
