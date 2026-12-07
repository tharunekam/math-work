"""Preserve the exact independently audited W51 original artifact as a Git blob."""

import base64
from hashlib import sha1, sha256
from io import BytesIO
import json
import os
from pathlib import Path
import urllib.error
import urllib.parse
import urllib.request
import zipfile


REPO = "tharunekam/math-work"
RUN = 47627080076
JOB = 146010870414
ARTIFACT = 15985246045
SOURCE = "d72350c3efa5505ff832084d8131b1884f9fb27c"
DIGEST = "fb3fcf54ee275560c9dbc5ff6163d78ff1f96e210db5c485bd4ea367ca99913b"
BLOB = "e2ced2c0248eff0de7c0d80c5bdc098707f713ca"
SIZE = 1616710
ROOT = Path("research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/verification/canonical-original-native")
OUTPUT = Path("original-custody")
OUTPUT.mkdir(exist_ok=True)
API = "https://api.github.com/repos/" + REPO


class SignedDownloadRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        redirected = super().redirect_request(req, fp, code, msg, headers, newurl)
        if redirected is not None:
            redirected.remove_header("Authorization")
        return redirected


opener = urllib.request.build_opener(SignedDownloadRedirect())


def api(path, body=None, binary=False):
    payload = None if body is None else json.dumps(body).encode()
    request = urllib.request.Request(
        API + path, data=payload,
        headers={
            "Authorization": "Bearer " + os.environ["GH_TOKEN"],
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "X-GitHub-Api-Version": "2022-11-28",
        },
        method="GET" if body is None else "POST",
    )
    with opener.open(request, timeout=120) as response:
        data = response.read()
    return data if binary else json.loads(data)


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


run = api("/actions/runs/" + str(RUN))
job = api("/actions/jobs/" + str(JOB))
artifact = api("/actions/artifacts/" + str(ARTIFACT))
assert run["id"] == RUN and job["id"] == JOB and job["run_id"] == RUN
assert run["head_sha"] == job["head_sha"] == SOURCE
assert run["status"] == job["status"] == "completed"
assert run["conclusion"] == job["conclusion"] == "success"
assert artifact["id"] == ARTIFACT and artifact["workflow_run"]["id"] == RUN
assert artifact["workflow_run"]["head_sha"] == SOURCE
assert artifact["workflow_run"]["head_repository_id"] == 1481102258
assert artifact["workflow_run"]["head_branch"] == "research/math-fleet/w51"
assert artifact["size_in_bytes"] == SIZE
assert artifact["digest"] == "sha256:" + DIGEST
metadata = dict(run=run, job=job, artifact=artifact)
(OUTPUT / "original-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")

raw = api("/actions/artifacts/" + str(ARTIFACT) + "/zip", binary=True)
assert len(raw) == SIZE and sha256(raw).hexdigest() == DIGEST and git_blob(raw) == BLOB
(OUTPUT / "original.zip").write_bytes(raw)
provenance_raw = (ROOT / "47627080076/strict-replay/immutable-provenance.json").read_bytes()
assert sha256(provenance_raw).hexdigest() == "f75b030f18340d45e9def0e56ad0bda97baeccc6651051f41ee39e8ef8019ce1"
provenance = json.loads(provenance_raw)
assert provenance["passed"] and provenance["source_commit"] == SOURCE
with zipfile.ZipFile(BytesIO(raw)) as archive:
    names = archive.namelist()
    assert len(names) == 583 and len(set(names)) == len(names) and archive.testzip() is None
    receipt = json.loads(archive.read("receipt.json"))
    assert receipt["evidence_commit"] == SOURCE and receipt["run_id"] == str(RUN)
    assert receipt["passed"] and receipt["require_warning_free"] and not receipt["root_proved"]
    assert len(receipt["files"]) == len(provenance["modules"]) == 142
    assert set(receipt["files"]) == set(provenance["modules"])
    assert sum(len(item["axioms"]) for item in receipt["files"].values()) == 437
    for name, item in receipt["files"].items():
        assert item["passed"] and item["exit"] == 0
        expected = provenance["modules"][name]
        assert expected["passed"] and expected["exit"] == 0
        assert git_blob(archive.read(name + ".lean")) == expected["matched_git_source"]
    assert json.loads(archive.read("numerical.json")) == provenance["independent_numerical"]
    assert len(provenance["independent_numerical"]["matched_receipts"]) == 16

try:
    created = api("/git/blobs", {"encoding": "base64", "content": base64.b64encode(raw).decode()})
except (urllib.error.HTTPError, TimeoutError) as error:
    if isinstance(error, urllib.error.HTTPError) and error.code not in {502, 503, 504}:
        raise
    created = api("/git/blobs/" + BLOB)
assert created["sha"] == BLOB
returned = api("/git/blobs/" + BLOB)
assert returned["sha"] == BLOB and returned["size"] == SIZE and returned["encoding"] == "base64"
assert base64.b64decode(returned["content"]) == raw
result = {
    "status": "ORIGINAL_BINARY_GIT_BLOB_CREATED_AND_READ_BACK",
    "workflow_source": os.environ["GITHUB_SHA"],
    "custody_run": os.environ["GITHUB_RUN_ID"],
    "original_run": RUN,
    "original_job": JOB,
    "original_artifact": ARTIFACT,
    "original_source": SOURCE,
    "archive_bytes": SIZE,
    "archive_sha256": DIGEST,
    "archive_git_blob": BLOB,
    "independently_replayed_modules": 142,
    "independently_replayed_exports": 437,
    "independent_numerical_receipts": 16,
    "provenance_sha256": sha256(provenance_raw).hexdigest(),
    "repository_refs_updated": False,
    "new_lean_execution": False,
    "root_proved": False,
}
(OUTPUT / "custody-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
print("W51_ORIGINAL_CUSTODY " + json.dumps(result, sort_keys=True), flush=True)
