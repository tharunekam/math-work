"""Retain the exact three-proof Actions artifact on the named verification branch."""

import base64
import hashlib
import io
import json
import os
from pathlib import PurePosixPath
import subprocess
import urllib.parse
import urllib.request
import zipfile

REPO = "tharunekam/math-work"
BRANCH = "verification/w9061618-e1052-artifact-16157762396"
ORIGIN = "https://api.github.com/repos/" + REPO
SOURCE_RUN = 48008321978
SOURCE_JOB = 147279850066
SOURCE_SHA = "a4c5852c7f9e68e9bda290ea26514e3007cf6735"
CANDIDATE = "f9c7caeb9edcf941d230703efd8ba2b294b57921"
BASE = "0aa280e36f1e529f6643d245454d6a81b5050795"
ARTIFACT = 16157762396
ZIP_SHA = "73c2a2bbda5661ac50b5c8627009167ba42a273f3155d53200fc08ef9b5d3afc"
ROOT = "verification/erdos1052/registered83-5382/publication/original-stock-48008321978/"
EXPECTED = {
    "968f4bafa0a2b75addb8871e2ddf361b160fd65df441307be1293a6b90ca2c42",
    "c2f7f0578fb645f72b70418a56a4c63da9411c04ce1746d7d8e44ac998391d76",
    "26bcf34ecae813dce95ef9318befbab33dafc9f47b1104a498da87a373647127",
}
token = os.environ["GH_TOKEN"]
headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
           "User-Agent": "erdos1052-original-receipt-retention", "X-GitHub-Api-Version": "2022-11-28"}

def api(path, method="GET", body=None):
    content = None if body is None else json.dumps(body).encode("utf-8")
    req = urllib.request.Request(ORIGIN + path, data=content, method=method, headers=headers)
    with urllib.request.urlopen(req, timeout=90) as res:
        return json.load(res)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def chunks(kind, name, data):
    encoded = base64.b64encode(data).decode()
    for offset in range(0, max(1, len(encoded)), 3000):
        print(kind, name, offset, encoded[offset:offset+3000], flush=True)

assert os.environ["GITHUB_REPOSITORY"] == REPO
assert os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH
meta = api(f"/actions/artifacts/{ARTIFACT}")
assert meta["id"] == ARTIFACT and not meta["expired"]
assert meta["size_in_bytes"] == 52855 and meta["digest"] == "sha256:" + ZIP_SHA
assert meta["workflow_run"]["id"] == SOURCE_RUN and meta["workflow_run"]["head_sha"] == SOURCE_SHA
# Curl strips the Authorization header when following the redirect to artifact storage.
archive = subprocess.check_output(["curl", "--fail", "--silent", "--show-error", "--location",
    "--retry", "3", "--header", "Authorization: Bearer " + token, "--header",
    "Accept: application/vnd.github+json", ORIGIN + f"/actions/artifacts/{ARTIFACT}/zip"])
assert len(archive) == 52855 and sha256(archive) == ZIP_SHA
chunks("ORIGINAL_ZIP64", str(ARTIFACT), archive)
contents = {}
with zipfile.ZipFile(io.BytesIO(archive)) as packet:
    assert packet.testzip() is None
    for member in packet.infolist():
        if member.is_dir():
            continue
        path = PurePosixPath(member.filename)
        assert not path.is_absolute() and ".." not in path.parts and "\\" not in member.filename
        assert str(path) == member.filename and str(path) not in contents
        contents[str(path)] = packet.read(member)

folders = sorted(name[:-len("/verdict.json")] for name in contents if name.endswith("/verdict.json"))
assert len(folders) == 3
seen = set()
for target in folders:
    def member(name):
        return contents[target + "/" + name]
    source_sha = sha256(member("submitted.lean"))
    seen.add(source_sha)
    proof = json.loads(member("provenance.json"))
    v = json.loads(member("verdict.json"))
    assert proof["sha256"] == source_sha and proof["commit"] == CANDIDATE and proof["base"] == BASE
    assert proof["target"] == target and proof["accepted"] is True
    assert v["ok"] is True and v["verdict"] == "accepted" and v["theorem"] == "OMA.solution"
    assert v["errors"] == []
    for stage in ["checkout", "lint", "checker"]:
        command = json.loads(member(stage + "-command.json"))
        assert command["exit"] == 0
        assert target in " ".join(command["command"])
        member(stage + ".stdout")
        member(stage + ".stderr")
    for name in sorted(k for k in contents if k.startswith(target + "/")):
        chunks("ORIGINAL_MEMBER64", name, contents[name])
assert seen == EXPECTED
index = {"source_repository": REPO, "source_run": SOURCE_RUN, "source_job": SOURCE_JOB,
    "source_workflow_commit": SOURCE_SHA, "tested_commit": CANDIDATE, "base": BASE,
    "artifact_id": ARTIFACT, "archive_sha256": ZIP_SHA, "archive_bytes": len(archive),
    "files": {path: {"bytes": len(data), "sha256": sha256(data), "git_blob": git_blob(data)}
              for path, data in sorted(contents.items())}}
print("ORIGINAL_INDEX", json.dumps(index, sort_keys=True, separators=(",", ":")), flush=True)
files = {"original/" + k: v for k, v in contents.items()}
files["original.zip"] = archive
files["index.json"] = (json.dumps(index, indent=2, sort_keys=True) + "\n").encode()
head = os.environ["GITHUB_SHA"]
ref = "/git/ref/heads/" + urllib.parse.quote(BRANCH, safe="/")
assert api(ref)["object"]["sha"] == head
base_tree = api("/git/commits/" + head)["tree"]["sha"]
tree = []
ids = {}
for name, data in sorted(files.items()):
    digest = git_blob(data)
    if digest not in ids:
        blob = api("/git/blobs", "POST", {"encoding": "base64", "content": base64.b64encode(data).decode()})
        assert blob["sha"] == digest
        ids[digest] = True
    tree.append({"path": ROOT + name, "mode": "100644", "type": "blob", "sha": digest})
tree_sha = api("/git/trees", "POST", {"base_tree": base_tree, "tree": tree})["sha"]
commit = api("/git/commits", "POST", {"tree": tree_sha, "parents": [head],
             "message": "Erdős 1052: retain authenticated original checker archive and all three exact receipts"})["sha"]
assert api(ref)["object"]["sha"] == head
updated = api("/git/refs/heads/" + urllib.parse.quote(BRANCH, safe="/"),
              "PATCH", {"sha": commit, "force": False})
assert updated["object"]["sha"] == commit
print("RETAINED_ORIGINALS", commit, tree_sha, len(contents), ZIP_SHA, flush=True)
