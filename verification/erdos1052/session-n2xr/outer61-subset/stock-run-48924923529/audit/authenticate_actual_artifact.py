#!/usr/bin/env python3
"""Authenticate the Outer61 actual-fork replay ZIP without executing archive content.

The original ZIP is read in place. Every regular member is authenticated and
extracted without overwriting differing files. Official failure receipts remain
failures; this transport/receipt verifier never manufactures acceptance.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import zipfile
from outer61_common import HERE, git_blob, load_binding, load_pins, read_json, require, sha, verify_bytes

def authenticate(zip_path, metadata_path, destination, binding_path):
    pins, binding = load_pins(), load_binding(binding_path)
    metadata = read_json(metadata_path)
    raw = zip_path.read_bytes()
    require(metadata["digest"] == "sha256:" + sha(raw), "GitHub artifact digest differs from ZIP")
    require(metadata["size_in_bytes"] == len(raw), "GitHub artifact ZIP size mismatch")
    require(metadata["name"] == pins["artifact_prefix"] + binding["worker_head"], "Wrong artifact name")
    require(metadata["workflow_run"]["id"] == binding["run_id"], "Wrong artifact run")
    require(metadata["workflow_run"]["head_sha"] == binding["worker_head"], "Wrong artifact worker")
    require(metadata["expired"] is False, "Artifact expired")
    files = {}
    with zipfile.ZipFile(zip_path) as archive:
        members = archive.infolist()
        regular_members = [info for info in members if not info.is_dir()]
        require(len(members) <= 64, "Unexpectedly large member count; original ZIP retained")
        require(sum(info.file_size for info in regular_members) <= 128 * 1024 * 1024, "Expanded archive exceeds bounded reader; original ZIP retained")
        require(all(info.file_size <= 64 * 1024 * 1024 for info in regular_members), "Oversized archive member; original ZIP retained")
        for info in members:
            name = info.filename
            path = PurePosixPath(name)
            require(not path.is_absolute() and not any(x in ("", ".", "..") for x in name.rstrip("/").split("/")), "Unsafe ZIP path")
            require("\\" not in name and "\x00" not in name, "Unsafe ZIP separator")
            if info.is_dir():
                continue
            require(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG), "Nonregular ZIP member")
            require(name not in files, "Duplicate ZIP member")
            files[name] = archive.read(info)
    require("SHA256SUMS.json" in files, "Missing original archive index")
    index = json.loads(files["SHA256SUMS.json"])
    indexed = {row["path"]: row for row in index}
    require(len(indexed) == len(index), "Duplicate index path")
    require(set(indexed) == set(files) - {"SHA256SUMS.json"}, "Index does not cover every other member exactly")
    for name, row in indexed.items():
        require(row["bytes"] == len(files[name]) and row["sha256"] == sha(files[name]), "Indexed bytes differ: " + name)
    # Preserve all authenticated raw members even if a later receipt gate fails.
    destination.mkdir(parents=True, exist_ok=True)
    required_bytes = sum(len(data) for name,data in files.items() if not (destination / name).exists())
    require(shutil.disk_usage(destination).free >= required_bytes + 2 * 1024 * 1024, "Insufficient extraction space; original ZIP retained")
    resolved = destination.resolve()
    for name, data in files.items():
        output = destination / name
        require(output.resolve().is_relative_to(resolved), "Extraction would escape destination")
        require(not output.is_symlink(), "Existing extraction symlink")
        output.parent.mkdir(parents=True, exist_ok=True)
        if output.exists():
            require(output.is_file() and output.read_bytes() == data, "Existing extracted member differs: " + name)
        else:
            output.write_bytes(data)
    member_rows = [{"path":name, "bytes":len(data), "sha256":sha(data)} for name,data in sorted(files.items())]
    (destination.parent / "zip-member-index.json").write_text(json.dumps(member_rows,indent=2)+"\n")
    manifest = json.loads(files["candidate-manifest.json"])
    receipt = json.loads(files["receipt.json"])
    commands = json.loads(files["commands.json"])
    verdict = json.loads(files["verdict.json"])
    verify_bytes(files["candidate-manifest.json"], pins["manifest"], "Archived frozen manifest")
    require(files["candidate-manifest.json"] == (HERE / "expected-manifest.json").read_bytes(), "Manifest byte mismatch")
    source = files["submission.lean"]
    verify_bytes(source, pins["source"], "Archived source")
    require(manifest["source_checkpoint"] == pins["source_checkpoint"], "Wrong source checkpoint")
    require(receipt["source_sha256"] == manifest["candidate_sha256"] == pins["source"]["sha256"], "Receipt source digest mismatch")
    require(receipt["source_bytes"] == manifest["candidate_bytes"] == pins["source"]["bytes"], "Receipt source size mismatch")
    require(receipt["proof_blob"] == manifest["candidate_git_blob"] == pins["source"]["git_blob"], "Receipt proof blob mismatch")
    for key, receipt_key in [("upstream_base","base_commit"),("formal_commit","formal_commit"),("mathlib_commit","mathlib_commit")]:
        require(manifest[key] == receipt[receipt_key] == pins[key], "Canonical/toolchain pin mismatch: " + key)
    require(manifest["session_id"] == receipt["session_id"] == pins["session_id"], "Wrong session")
    require(receipt["worker_head"] == binding["worker_head"], "Receipt worker mismatch")
    require(receipt["target"] == manifest["target"] == pins["target"], "Receipt target mismatch")
    require(receipt["commands"] == commands and receipt["verdict"] == verdict, "Standalone command/verdict mismatch")
    require(pins["verification_mode"] == receipt["verification_mode"] == "submission_replay", "Actual-fork replay mode required")
    require(manifest["submission_repository"] == receipt["submission_repository"] == pins["submission_repository"], "Actual fork repository mismatch")
    require(manifest["submission_commit"] == receipt["submission_commit"] == receipt["tested_commit"] == pins["submission_commit"], "Actual fork commit mismatch")
    require(manifest["expected_clean_tree"] == receipt["expected_clean_tree"] == receipt["tested_tree"] == pins["expected_clean_tree"], "Actual fork tree mismatch")
    proof_path = "proofs/" + pins["target"] + ".lean"
    actual_binding = {
        "mode":"submission_replay", "repository":pins["submission_repository"],
        "tested_commit":pins["submission_commit"], "tested_tree":pins["expected_clean_tree"],
        "parents":[pins["upstream_base"]], "diff":"A\t" + proof_path,
        "proof_blob":pins["source"]["git_blob"], "proof_sha256":pins["source"]["sha256"],
        "proof_bytes":pins["source"]["bytes"], "canonical_objects":pins["canonical_objects"],
    }
    require(json.loads(files["before-submission-binding.json"]) == json.loads(files["after-submission-binding.json"]) == receipt["submission_binding"] == actual_binding, "Actual fork bindings differ before/after or from immutable pins")
    require(manifest["initial_stock_acceptance"] == pins["initial_stock_acceptance"], "Initial acceptance provenance mismatch")
    require("Lean (version 4.33.1," in receipt["lean_version"] and pins["lean_commit"] in receipt["lean_version"], "Wrong Lean compiler")
    require(files["lean-version.stdout"].decode() == receipt["lean_version"], "Lean version stream mismatch")
    require(files["lean-version-install"] == files["lean-version.stdout"], "Installed/used Lean versions differ")
    require(files["formal-pin.stdout"].decode().strip() == pins["formal_commit"], "Formal stream mismatch")
    for key, filename in [("tested_commit","tested-commit"),("tested_tree","tested-tree"),("proof_blob","proof-blob")]:
        require(re.fullmatch(r"[0-9a-f]{40}", receipt[key]), "Malformed staged Git identity")
        require(files[filename].decode().strip() == receipt[key], "Staged identity stream mismatch")
    before = json.loads(files["before-trusted-inputs.json"])
    after = json.loads(files["after-trusted-inputs.json"])
    require(before == after == receipt["trusted_inputs"] == pins["trusted_inputs"], "Trusted inputs changed or are unpinned")
    checker_hashes = json.loads(files["checker-sha256.json"])
    expected_checks = {name:row["sha256"] for name,row in pins["trusted_inputs"].items() if name.startswith("tools/")}
    require(checker_hashes == expected_checks, "Staging checker SHA256 map differs")
    require(manifest["known_canonical_checker_blobs"] == {name:row["git_blob"] for name,row in pins["trusted_inputs"].items()}, "Canonical Git blob map differs")
    names = [c["name"] for c in commands]
    require(len(names) == len(set(names)), "Duplicate command name")
    require(names[:4] == ["lean-version","formal-pin","lint","stock-check"], "Unexpected initial command order")
    require(names[4:] in [[],["canonical-prebuild"],["canonical-prebuild","stock-check-after-prebuild"]], "Unexpected checker retry sequence")
    target = "proofs/" + pins["target"] + ".lean"
    lint = json.loads(files["lint.stdout"])
    require(lint["ok"] and lint["target"] == pins["expected_target"], "Linter target mismatch")
    expected_commands = {
        "lean-version":["lean","--version"],
        "formal-pin":["git","rev-parse","HEAD"],
        "lint":["python3","-I","tools/lint.py",target,"data/catalog.json"],
        "canonical-prebuild":["timeout","3600","lake","build",lint["imports"]],
    }
    stock = []
    for command in commands:
        name = command["name"]
        for stream in ["stdout","stderr"]:
            filename = name + "." + stream
            require(sha(files[filename]) == command[stream+"_sha256"], "Command stream mismatch: " + filename)
        require(type(command["exit_code"]) is int, "Missing command exit")
        require(isinstance(command["seconds"],(int,float)) and command["seconds"] >= 0, "Invalid command duration")
        if name.startswith("stock-check"):
            require(len(command["command"]) == 5 and command["command"][:4] == ["bash","-x","tools/check.sh",target], "Unexpected stock checker command")
            require(command["command"][4].endswith("/results/verdict.json"), "Unexpected verdict destination")
            stock.append(command)
        else:
            require(command["command"] == expected_commands[name], "Unexpected command: " + name)
    require(stock[-1]["exit_code"] == receipt["exit_code"], "Final stock exit mismatch")
    require(all(c["exit_code"] == 0 for c in commands[:3]), "Preliminary command failed")
    if "canonical-prebuild" in names:
        initial = json.loads(files["initial-verdict.json"])
        require(stock[0]["exit_code"] == 2 and initial.get("verdict") == "fault" and initial.get("reason","").startswith("could not build imported module "), "Unauthorized retry condition")
        if len(stock) == 2:
            require(commands[names.index("canonical-prebuild")]["exit_code"] == 0, "Retried after failed prebuild")
            require(stock[0]["command"] == stock[1]["command"], "Retry changed stock command")
    require(verdict["file"] == target and verdict["target"] == pins["expected_target"] and verdict["theorem"] == pins["theorem"] and verdict["polarity"] == "proof", "Official verdict target/signature mismatch")
    return {
        "authentication":"PASS", "verification_mode":pins["verification_mode"],
        "run_id":binding["run_id"], "job_id":binding["job_id"], "worker_head":binding["worker_head"],
        "artifact_id":metadata["id"], "artifact_name":metadata["name"],
        "zip_bytes":len(raw), "zip_sha256":sha(raw), "github_digest_matches":True,
        "zip_regular_members":len(files), "indexed_members":len(indexed), "all_member_bytes_and_hashes_match":True,
        "source_sha256":pins["source"]["sha256"], "source_bytes":pins["source"]["bytes"],
        "source_git_blob":pins["source"]["git_blob"], "source_checkpoint":pins["source_checkpoint"],
        "manifest_sha256":pins["manifest"]["sha256"], "manifest_git_blob":pins["manifest"]["git_blob"],
        "base_commit":pins["upstream_base"], "tested_commit":receipt["tested_commit"], "tested_tree":receipt["tested_tree"],
        "trusted_inputs_unchanged":True, "stock_exit_code":receipt["exit_code"],
        "actual_fork_binding":actual_binding, "actual_fork_bound_before_and_after":True,
        "official_verdict":verdict, "commands":commands,
        "note":"Authenticated actual publication fork, sole canonical parent and exact before/after bindings. The unchanged official stock verdict remains authoritative.",
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip",type=Path)
    parser.add_argument("metadata",type=Path)
    parser.add_argument("destination",type=Path)
    parser.add_argument("--binding",required=True,type=Path)
    args = parser.parse_args()
    print(json.dumps(authenticate(args.zip,args.metadata,args.destination,args.binding),indent=2))

if __name__ == "__main__":
    main()
