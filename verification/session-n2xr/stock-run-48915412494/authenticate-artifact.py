#!/usr/bin/env python3
"""Authenticate this exact Actions artifact; never execute archived content."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

ROOT = Path(__file__).resolve().parent
RUN_ID = 48915412494
JOB_ID = 150441057795
WORKER = "889438831b4982657b2bcda264ed5cda8302020f"
SOURCE = "3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409"
BASE = "c222c2e6059b7489cb6a4632beb43a73ba3f210b"
FORK = "fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab"
TREE = "93b024d561903560899db51c1c3c3cc7d8654b81"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(name):
    return json.loads((ROOT / name).read_bytes())


provenance = read_json("provenance-inputs.json")
trusted = read_json("canonical-trusted-objects.json")
fork_readback = read_json("fork-readback.json")
run = read_json("completed-run.json")
job = read_json("completed-job.json")
artifact = read_json("artifact-metadata.json")
manifest_bytes = provenance["worker_manifest"]["content"].encode()
manifest = json.loads(manifest_bytes)
require(run["id"] == RUN_ID and run["head_sha"] == WORKER, "Wrong workflow run")
require(run["status"] == "completed", "Workflow has not completed")
require(run["path"] == ".github/workflows/erdos64-parent-n2xr.yml", "Wrong workflow")
require(job["id"] == JOB_ID and job["run_id"] == RUN_ID, "Wrong job")
require(job["head_sha"] == WORKER and job["status"] == "completed", "Wrong job head/status")
require(artifact["workflow_run"]["id"] == RUN_ID, "Artifact is from another run")
require(artifact["workflow_run"]["head_sha"] == WORKER, "Artifact is from another worker")
require(artifact["name"] == "e64-parent-n2xr-" + WORKER, "Unexpected artifact name")
require(not artifact["expired"], "Expired artifact")
require(manifest["candidate_sha256"] == SOURCE and manifest["candidate_bytes"] == 523692,
        "Worker manifest changed source")
require(git_blob(manifest_bytes) == provenance["worker_manifest"]["git_blob"],
        "Worker manifest Git identity mismatch")
for name in ("worker_workflow", "worker_driver"):
    require(git_blob(provenance[name]["content"].encode()) == provenance[name]["sha"],
            name + " Git identity mismatch")
require(trusted["upstream_base"] == manifest["upstream_base"] == BASE, "Canonical base differs")
require(provenance["canonical_commit"]["sha"] == BASE, "Canonical commit readback differs")
require(manifest["submission_repository"] == fork_readback["repository"] == "tharunekam/open-math-agents", "Wrong submission fork")
require(manifest["submission_commit"] == fork_readback["commit"]["sha"] == FORK, "Wrong real fork commit")
require(manifest["expected_clean_tree"] == fork_readback["commit"]["tree"]["sha"] == TREE, "Wrong real fork tree")
require([p["sha"] for p in fork_readback["commit"]["parents"]] == [BASE], "Fork has wrong canonical parent")
require(fork_readback["proof"]["sha"] == manifest["candidate_git_blob"], "Real fork proof blob differs")
require(fork_readback["canonical_import"]["sha"] == fork_readback["fork_import"]["sha"] == manifest["expected_import_git_blob"], "Real fork import differs")
for name, expected_blob, expected_sha in (
    ("worker_workflow", "613c748d28ffedce28cacfda4ae27df62fd4ff0f", "8c8a74f4bd05cd014a292271e2537c264f5d080ef9ed2464ee9d6ce7b4ead47a"),
    ("worker_driver", "907b6441d0f52907f76ae7a9a9f8432ee8672ac6", "3a0dd463e3077692078918d34d58af703ce4526ed408fbc9d038b2c7e25ccd7b"),
):
    require(provenance[name]["sha"] == expected_blob, "Unreviewed " + name)
    require(sha(provenance[name]["content"].encode()) == expected_sha, "Reviewed source hash differs: " + name)

archive_bytes = (ROOT / "artifact.zip").read_bytes()
archive_sha = sha(archive_bytes)
require(artifact.get("digest") == "sha256:" + archive_sha, "GitHub artifact ZIP digest mismatch")
require(len(archive_bytes) == artifact["size_in_bytes"], "GitHub artifact ZIP size mismatch")
files = {}
with zipfile.ZipFile(ROOT / "artifact.zip") as archive:
    entries = archive.infolist()
    require(len(entries) <= 200, "Unexpectedly many artifact members")
    require(sum(entry.file_size for entry in entries) <= 100_000_000,
            "Unexpectedly large extracted artifact")
    for entry in entries:
        path = PurePosixPath(entry.filename)
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in entry.filename,
                "Unsafe ZIP path")
        require(not stat.S_ISLNK(entry.external_attr >> 16), "Symlink in artifact")
        if entry.is_dir():
            continue
        require(entry.filename not in files, "Duplicate ZIP member")
        files[entry.filename] = archive.read(entry)

sums = json.loads(files["SHA256SUMS.json"])
index = {row["path"]: row for row in sums}
require(len(index) == len(sums), "Duplicate artifact index paths")
require(set(index) == set(files) - {"SHA256SUMS.json"}, "ZIP/index membership differs")
for path, row in index.items():
    require(len(files[path]) == row["bytes"] and sha(files[path]) == row["sha256"],
            "Indexed byte mismatch: " + path)

obj = lambda name: json.loads(files[name])
receipt, commands, verdict = obj("receipt.json"), obj("commands.json"), obj("verdict.json")
require(files["candidate-manifest.json"] == manifest_bytes, "Archived/worker manifests differ")
source = files["submission.lean"]
require(sha(source) == SOURCE == receipt["source_sha256"], "Archived source SHA mismatch")
require(len(source) == 523692 == receipt["source_bytes"], "Archived source length mismatch")
require(git_blob(source) == manifest["candidate_git_blob"] == receipt["proof_blob"],
        "Archived source Git blob mismatch")
require(receipt["worker_head"] == WORKER, "Receipt worker differs")
require(receipt["session_id"] == "sess-20261211-2304-n2xr", "Wrong session receipt")
for key in ("target", "formal_commit", "mathlib_commit"):
    require(receipt[key] == manifest[key], "Receipt/manifest mismatch: " + key)
require(receipt["base_commit"] == manifest["upstream_base"], "Receipt base mismatch")
for filename, key in (("tested-commit", "tested_commit"), ("tested-tree", "tested_tree"),
                      ("proof-blob", "proof_blob")):
    actual = files[filename].decode().strip()
    require(re.fullmatch("[a-f0-9]{40}", actual) and actual == receipt[key],
            "Recorded identity mismatch: " + filename)
require(commands == receipt["commands"] and verdict == receipt["verdict"],
        "Receipt duplicates disagree")
for command in commands:
    for stream in ("stdout", "stderr"):
        name = command["name"] + "." + stream
        require(sha(files[name]) == command[stream + "_sha256"], "Command stream mismatch: " + name)
stock_commands = [c for c in commands if c["name"].startswith("stock-check")]
require(stock_commands and stock_commands[-1]["exit_code"] == receipt["exit_code"],
        "Final stock command/receipt exit mismatch")
target_path = "proofs/" + manifest["target"] + ".lean"
require(verdict["file"] == target_path and verdict["target"] == manifest["expected_target"],
        "Official verdict target mismatch")
require(receipt["verification_mode"] == "submission_replay", "Initial synthetic receipt substituted for replay")
require(receipt["submission_repository"] == "tharunekam/open-math-agents", "Receipt fork repository differs")
require(receipt["tested_commit"] == receipt["submission_commit"] == FORK, "Receipt must test actual fork commit")
require(receipt["tested_tree"] == receipt["expected_clean_tree"] == TREE, "Receipt must test actual fork tree")
expected_binding = {
    "mode": "submission_replay", "repository": "tharunekam/open-math-agents",
    "tested_commit": FORK, "tested_tree": TREE, "parents": [BASE],
    "diff": "A\t" + target_path, "proof_blob": manifest["candidate_git_blob"],
    "proof_sha256": SOURCE, "proof_bytes": 523692,
    "canonical_objects": {"tools": trusted["tools_tree"], "data/catalog.json": trusted["trusted_blobs"]["data/catalog.json"]},
}
require(obj("before-submission-binding.json") == obj("after-submission-binding.json") == receipt["submission_binding"] == expected_binding,
        "Before/after actual fork binding differs from independent readback")
before, after = obj("before-trusted-inputs.json"), obj("after-trusted-inputs.json")
require(before == after == receipt["trusted_inputs"], "Trusted inputs changed")
require(set(before) == set(trusted["trusted_blobs"]), "Unexpected trusted input set")
for path, blob in trusted["trusted_blobs"].items():
    require(before[path]["git_blob"] == blob, "Trusted input differs from canonical base: " + path)
for path, digest in obj("checker-sha256.json").items():
    require(before[path]["sha256"] == digest, "Staging/driver checker hash mismatch: " + path)
version = files["lean-version.stdout"].decode()
require("Lean (version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
        "Wrong Lean runtime")
require(receipt["lean_version"] == version, "Receipt Lean version mismatch")
require(files["formal-pin.stdout"].decode().strip() == manifest["formal_commit"],
        "Formal Conjectures pin mismatch")
lint = obj("lint.stdout")
require(lint["ok"] and lint["target"] == manifest["expected_target"], "Initial lint did not pass")
if verdict.get("verdict") == "accepted":
    require(receipt["exit_code"] == 0 and verdict.get("ok") and verdict.get("polarity") == "proof",
            "Inconsistent acceptance receipt")
    require(run["conclusion"] == "success" and job["conclusion"] == "success",
            "Accepted receipt in unsuccessful workflow")

extracted = ROOT / "archive"
extracted.mkdir(exist_ok=True)
for path, data in files.items():
    dest = extracted / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        require(dest.read_bytes() == data, "Existing extraction differs: " + path)
    else:
        dest.write_bytes(data)

report = {
    "session_id": "sess-20261211-2304-n2xr", "run_id": RUN_ID, "job_id": JOB_ID,
    "worker_commit": WORKER, "artifact_id": artifact["id"],
    "zip_bytes": len(archive_bytes), "zip_sha256": archive_sha,
    "github_zip_digest_verified": True, "zip_members": len(files),
    "indexed_members_verified": len(index), "worker_manifest_exact": True,
    "canonical_trusted_objects_verified": True, "trusted_inputs_unchanged": True,
    "verdict": verdict.get("verdict"), "reason": verdict.get("reason"),
    "exit_code": receipt["exit_code"], "tested_commit": receipt["tested_commit"],
    "tested_tree": receipt["tested_tree"], "proof_blob": receipt["proof_blob"],
    "source_sha256": SOURCE, "source_bytes": len(source),
    "tested_identity_scope": "Actual submission-fork commit/tree and sole canonical parent, bound before and after unchanged stock checking.",
    "verification_mode": "submission_replay", "actual_fork_binding": expected_binding,
    "workflow_conclusion": run["conclusion"], "job_conclusion": job["conclusion"],
    "checker_command": stock_commands[-1],
}
(ROOT / "archive-authentication.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
