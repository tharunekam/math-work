"""Recover the validated archive and five-file receipt from the fixed W116 stock run."""
import base64
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.error import HTTPError
from urllib.parse import urlsplit
from urllib.request import build_opener, HTTPRedirectHandler, Request

REPOSITORY = "tharunekam/math-work"
API = "https://api.github.com/repos/" + REPOSITORY
RUN = 47555494428
ATTEMPT = 1
JOB = 145784674151
WORKFLOW = "d333db927749519817183baf6939fef27d26322b"
BASE = "cb151dc4c59778f93d1616d2876f36655f85e5d8"
HEAD = "28a1b04b1be3d9cc6c2ded8ead842b3b31e2d7c6"
NAME = f"w116-current-base-{HEAD}-attempt-{ATTEMPT}"
PAYLOAD = Path("verification/w116-current-base-20261205")
VALIDATOR_COMMIT = "b866390f726234d5f8585b712b1e89fcfed3c17e"
CHECKS = {
    "prepare_receipt.py": "5ad288ddfac2e40b73c3eb4ed2406764f1f43e0c",
    "validate_results.py": "34ab31f1fd70f4d99a0be8208c944342a6eeb7f7",
    "verify.py": "8bfac3997b0a680bd3be493ed35a98b50d72617c",
    "manifest.json": "da5659ab91a3ea409702c1d87d41f2f66a0d8cf0",
    "binding.json": "108852a16cda93a7f8e10c958c44bf14dff0d9f0",
    "native-smoke.json": "ff1b6abf4b1691aa9c00faca7ab3b80a0fd36be5",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


class DownloadRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        require(urlsplit(newurl).scheme == "https", "Non-HTTPS artifact redirect")
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new:
            new.remove_header("Authorization")
        return new


def request(endpoint, obj=None, binary=False):
    req = Request(API + endpoint, data=None if obj is None else json.dumps(obj).encode())
    req.add_unredirected_header("Authorization", "Bearer " + os.environ["RECOVERY_TOKEN"])
    req.add_header("Accept", "application/vnd.github+json")
    req.add_header("X-GitHub-Api-Version", "2022-11-28")
    if obj is not None:
        req.add_header("Content-Type", "application/json")
    try:
        with build_opener(DownloadRedirect).open(req, timeout=90) as res:
            data = res.read()
    except HTTPError as exc:
        raise RuntimeError(f"GitHub {req.get_method()} "
                           f"{endpoint.split('?')[0]} failed ({exc.code})") from None
    return data if binary else json.loads(data)


def confirmed_marker(marker):
    require(set(marker) == {"run", "attempt", "job", "artifact_id", "archive_sha256"},
            "Unexpected recovery marker shape")
    require((marker["run"], marker["attempt"], marker["job"]) == (RUN, ATTEMPT, JOB),
            "Marker does not identify the approved attempt and job")
    art = marker["artifact_id"]
    digest = marker["archive_sha256"]
    require(type(art) is int and art > 0 and isinstance(digest, str)
            and re.fullmatch(r"[0-9a-f]{64}", digest), "Invalid artifact identity")
    run = request(f"/actions/runs/{RUN}/attempts/{ATTEMPT}")
    require((run["id"], run["run_attempt"], run["head_sha"], run["head_branch"],
             run["path"], run["status"], run["conclusion"], run["repository"]["full_name"]) ==
            (RUN, ATTEMPT, WORKFLOW, "research/math-fleet/w390", ".github/workflows/w116-current-base.yml",
             "completed", "success", REPOSITORY), "Stock attempt has not completed successfully at the expected revision")
    jobs = request(f"/actions/runs/{RUN}/attempts/{ATTEMPT}/jobs?per_page=100")
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Unexpected job roster")
    job = jobs["jobs"][0]
    require((job["id"], job["run_id"], job["name"], job["status"], job["conclusion"]) ==
            (JOB, RUN, "verify", "completed", "success"), "Stock job identity or verdict differs")
    successful = {s["name"] for s in job["steps"] if s["status"] == "completed" and s["conclusion"] == "success"}
    require({"Run all five stock kernels and axiom audits", "Archive each raw proof, checker stream and binding"}
            <= successful, "Missing successful primary verification or archive step")
    roster = request(f"/actions/runs/{RUN}/artifacts?name={NAME}&per_page=100")
    require(roster["total_count"] == 1 and [a["id"] for a in roster["artifacts"]] == [art],
            "Artifact is not the unique named primary archive of this run")
    meta = request(f"/actions/artifacts/{art}")
    require((meta["id"], meta["name"], meta["expired"], meta["digest"],
             meta["workflow_run"]["id"], meta["workflow_run"]["head_sha"]) ==
            (art, NAME, False, "sha256:" + digest, RUN, WORKFLOW), "Artifact metadata or official digest differs")
    return art, digest, meta["size_in_bytes"]


def store_verified(data):
    oid = git_blob(data)
    created = request("/git/blobs", {"encoding": "base64", "content": base64.b64encode(data).decode()})
    require(created["sha"] == oid, "Git returned an unexpected blob after upload")
    obj = request("/git/blobs/" + oid)
    require((obj["sha"], obj["encoding"], obj["size"]) == (oid, "base64", len(data)),
            "Git blob metadata differs on readback")
    require(base64.b64decode("".join(obj["content"].split()), validate=True) == data,
            "Git blob bytes differ on readback")
    return {"git_blob": oid, "bytes": len(data), "sha256": sha256(data).hexdigest()}


def main():
    marker = json.loads((Path("trigger") / PAYLOAD / "recovery/accepted-47555494428.json").read_bytes())
    validator = Path("validator") / PAYLOAD
    head = subprocess.check_output(["git", "-C", "validator", "rev-parse", "HEAD"], text=True).strip()
    require(head == VALIDATOR_COMMIT, "Unexpected independent validator revision")
    for name, oid in CHECKS.items():
        require(git_blob((validator / name).read_bytes()) == oid, f"Validator input changed: {name}")
    artifact, digest, size = confirmed_marker(marker)
    out = Path("recovered")
    out.mkdir(exist_ok=True)
    archive = out / "w116-stock-primary.zip"
    packed = request(f"/actions/artifacts/{artifact}/zip", binary=True)
    require(len(packed) == size and sha256(packed).hexdigest() == digest, "Downloaded ZIP failed official size or digest")
    archive.write_bytes(packed)
    env = {k: v for k, v in os.environ.items() if k not in {"RECOVERY_TOKEN", "GITHUB_TOKEN", "GH_TOKEN"}}
    receipt = subprocess.check_output([sys.executable, "-IB", str(validator / "prepare_receipt.py"), str(archive),
                                       "--artifact-id", str(artifact), "--sha256", digest, "--workflow", WORKFLOW,
                                       "--run", str(RUN), "--attempt", str(ATTEMPT), "--job", str(JOB)], env=env)
    record = json.loads(receipt)
    require((record["fork_head"], record["sole_parent_and_checker_commit"], record["workflow_commit"],
             record["workflow_run"], record["run_attempt"], record["job_id"]) ==
            (HEAD, BASE, WORKFLOW, RUN, ATTEMPT, JOB), "Receipt has the wrong fork or checker identity")
    require([f["label"] for f in record["files"]] == ["reduction", "H1", "H2", "H3", "H4"]
            and all(f["exit_code"] == 0 and f["raw_verdict"]["verdict"] == "accepted" for f in record["files"]),
            "Receipt is missing a primary acceptance")
    index = {"repository": REPOSITORY, "stock_run": RUN, "attempt": ATTEMPT, "job": JOB, "workflow_commit": WORKFLOW,
             "fork_head": HEAD, "base": BASE, "artifact_id": artifact, "validator_commit": VALIDATOR_COMMIT,
             "primary_archive": store_verified(packed), "five_file_receipt": store_verified(receipt)}
    serialized = json.dumps(index, sort_keys=True, separators=(",", ":"))
    (out / "recovery-index.json").write_text(serialized + "\n")
    print("W116_RECOVERY_INDEX " + serialized)


if __name__ == "__main__":
    main()
