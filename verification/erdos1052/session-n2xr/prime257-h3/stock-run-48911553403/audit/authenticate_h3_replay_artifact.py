#!/usr/bin/env python3
"""Authenticate the actual-fork H3 replay archive and extract data without executing it."""
from __future__ import annotations
import argparse, hashlib, json, re, stat, zipfile
from pathlib import Path, PurePosixPath

RUN = 48911553403
WORKER = "a90eaf9eb355db41393119c7538172b518f79de0"
SOURCE = "e71cfa755d362e278209908737b4e7b0f898c4578082cd1e188545a8e541ce66"
SOURCE_BYTES = 513219
SOURCE_BLOB = "eec33e8d4a11b916da9e65d0aeae141d4a0f6e8f"
BASE = "aed6d05bc9a371117f7e354194ef9cb0a144dc64"
FORK = "6a6d3d1d93fc7a393fe97909566cda9f65c7c318"
TREE = "a798fd94cea1e297b361482539845abccbb7979d"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def sha(b): return hashlib.sha256(b).hexdigest()
def require(condition, message):
    if not condition: raise ValueError(message)
def git_blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def main():
    p = argparse.ArgumentParser()
    p.add_argument("zip", type=Path)
    p.add_argument("metadata", type=Path, help="Exact artifact object from the run-specific REST list")
    p.add_argument("destination", type=Path)
    args = p.parse_args()
    metadata = json.loads(args.metadata.read_bytes())
    b = args.zip.read_bytes()
    require(metadata["digest"] == "sha256:" + sha(b), "GitHub artifact digest differs from ZIP bytes")
    require(metadata["size_in_bytes"] == len(b), "GitHub artifact ZIP size mismatch")
    require(metadata["name"] == "e1052-prime257-n2xr-" + WORKER, "Wrong artifact name")
    require(metadata["workflow_run"]["id"] == RUN, "Wrong artifact run")
    require(metadata["workflow_run"]["head_sha"] == WORKER, "Wrong artifact worker")
    require(metadata["expired"] is False, "Artifact expired")
    files = {}
    with zipfile.ZipFile(args.zip) as z:
        for info in z.infolist():
            name = info.filename
            path = PurePosixPath(name)
            require(not path.is_absolute() and not any(x in ("..", ".") for x in path.parts), "Unsafe ZIP path")
            require("\\" not in name and "\x00" not in name, "Unsafe ZIP separator")
            if info.is_dir(): continue
            require(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG), "ZIP member is not a regular file")
            require(name not in files, "Duplicate ZIP member")
            files[name] = z.read(info)
    require("SHA256SUMS.json" in files, "Missing archive index")
    sums = json.loads(files["SHA256SUMS.json"])
    indexed = {row["path"]: row for row in sums}
    require(len(indexed) == len(sums), "Duplicate index path")
    require(set(indexed) == set(files) - {"SHA256SUMS.json"}, "Archive index does not cover exactly every other member")
    for name, row in indexed.items():
        require(row["bytes"] == len(files[name]), "Indexed byte mismatch: " + name)
        require(row["sha256"] == sha(files[name]), "Indexed digest mismatch: " + name)
    manifest = json.loads(files["candidate-manifest.json"])
    receipt = json.loads(files["receipt.json"])
    commands = json.loads(files["commands.json"])
    verdict = json.loads(files["verdict.json"])
    source = files["submission.lean"]
    require(sha(source) == SOURCE == manifest["candidate_sha256"] == receipt["source_sha256"], "Candidate source digest mismatch")
    require(len(source) == SOURCE_BYTES == manifest["candidate_bytes"] == receipt["source_bytes"], "Candidate source byte mismatch")
    require(git_blob(source) == SOURCE_BLOB == manifest["candidate_git_blob"] == receipt["proof_blob"], "Candidate source Git blob mismatch")
    require(manifest["upstream_base"] == receipt["base_commit"] == BASE, "Canonical base mismatch")
    require(manifest["formal_commit"] == receipt["formal_commit"] == FORMAL, "Formal pin mismatch")
    require(manifest["mathlib_commit"] == receipt["mathlib_commit"] == MATHLIB, "Mathlib pin mismatch")
    require(receipt["worker_head"] == WORKER, "Receipt worker mismatch")
    require(receipt["target"] == manifest["target"], "Receipt target mismatch")
    require(receipt["commands"] == commands and receipt["verdict"] == verdict, "Separate command/verdict differs from receipt")
    require("Lean (version 4.33.1," in receipt["lean_version"] and LEAN_COMMIT in receipt["lean_version"], "Lean compiler pin mismatch")
    require(files["lean-version.stdout"].decode() == receipt["lean_version"], "Lean version stream differs from receipt")
    require(files["formal-pin.stdout"].decode().strip() == FORMAL, "Formal pin stream differs from receipt")
    for field, filename in [("tested_commit", "tested-commit"), ("tested_tree", "tested-tree"), ("proof_blob", "proof-blob")]:
        require(re.fullmatch("[a-f0-9]{40}", receipt[field]) is not None, "Malformed " + field)
        require(files[filename].decode().strip() == receipt[field], "Separate " + field + " differs from receipt")
    target = "proofs/" + manifest["target"] + ".lean"
    require(manifest["submission_repository"] == receipt["submission_repository"] == "tharunekam/open-math-agents", "Replay repository mismatch")
    require(manifest["submission_commit"] == receipt["submission_commit"] == receipt["tested_commit"] == FORK, "Actual fork commit mismatch")
    require(manifest["expected_clean_tree"] == receipt["expected_clean_tree"] == receipt["tested_tree"] == TREE, "Actual fork tree mismatch")
    require(receipt["verification_mode"] == "submission_replay", "Replay mode mismatch")
    binding = {"mode": "submission_replay", "repository": "tharunekam/open-math-agents",
               "tested_commit": FORK, "tested_tree": TREE, "parents": [BASE],
               "diff": "A\t" + target, "proof_blob": SOURCE_BLOB, "proof_sha256": SOURCE,
               "proof_bytes": SOURCE_BYTES,
               "canonical_objects": {"tools": "0162c8146b04cd24bad4e8db44e56face36b9e58",
                                     "data/catalog.json": "9c9b1d20803851094031450fef9edfa7c1ff393a"}}
    require(json.loads(files["before-submission-binding.json"]) == json.loads(files["after-submission-binding.json"]) == receipt["submission_binding"] == binding,
            "Before/after actual fork provenance mismatch")
    before = json.loads(files["before-trusted-inputs.json"])
    after = json.loads(files["after-trusted-inputs.json"])
    require(before == after == receipt["trusted_inputs"], "Trusted checker inputs changed")
    for name, blob in manifest["known_canonical_checker_blobs"].items():
        require(after[name]["git_blob"] == blob, "Known checker Git blob mismatch")
    checker_hashes = json.loads(files["checker-sha256.json"])
    require(all(after[name]["sha256"] == digest for name, digest in checker_hashes.items()), "Staging checker hashes differ from run hashes")
    for command in commands:
        for stream in ["stdout", "stderr"]:
            name = command["name"] + "." + stream
            require(sha(files[name]) == command[stream + "_sha256"], "Command stream mismatch: " + name)
    stock = [c for c in commands if c["name"].startswith("stock-check")]
    require(bool(stock), "Missing stock checker command")
    require(stock[-1]["exit_code"] == receipt["exit_code"], "Final stock command exit mismatch")
    require(stock[-1]["command"][:3] == ["bash", "-x", "tools/check.sh"], "Unexpected stock checker command")
    require(stock[-1]["command"][3] == "proofs/" + manifest["target"] + ".lean", "Wrong checked proof")
    args.destination.mkdir(parents=True, exist_ok=True)
    for name, content in files.items():
        out = args.destination / name
        out.parent.mkdir(parents=True, exist_ok=True)
        if out.exists(): require(out.read_bytes() == content, "Existing extracted member differs: " + name)
        else: out.write_bytes(content)
    print(json.dumps({
        "authentication": "PASS", "run_id": RUN, "worker_head": WORKER,
        "artifact_id": metadata["id"], "artifact_name": metadata["name"],
        "zip_bytes": len(b), "zip_sha256": sha(b), "github_digest_matches": True,
        "indexed_members": len(indexed), "zip_regular_members": len(files),
        "all_member_bytes_and_hashes_match": True,
        "source_sha256": SOURCE, "source_bytes": SOURCE_BYTES, "source_git_blob": SOURCE_BLOB,
        "base_commit": BASE, "tested_commit": receipt["tested_commit"], "tested_tree": receipt["tested_tree"],
        "stock_exit_code": receipt["exit_code"], "official_verdict": verdict,
        "commands": commands, "trusted_inputs_unchanged": True,
        "verification_mode": "submission_replay", "actual_fork_binding": binding,
        "note": "Transport, actual fork source and receipt authentication only. Acceptance remains the unchanged official stock verdict; Lean diagnostics and nonce-bound axiom observations are parsed separately."
    }, indent=2))

if __name__ == "__main__": main()
