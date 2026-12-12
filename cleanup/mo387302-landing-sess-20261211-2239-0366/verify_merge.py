#!/usr/bin/env python3
"""Authenticate the recorded MO 387302 merge and unchanged accepted input.

This verifies immutable Git source, captured GitHub metadata, and preserved
historical checker evidence. It does not run Lean or infer shallow ancestry.
"""
import argparse
import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path

SESSION = "sess-20261211-2239-0366"
SUBMISSION = "093ea227def3252497f8b434ccbda53c6dfd5006"
MERGE = "80d86a72ead58c4154d0ac5008ccf26ae0179918"
CANONICAL = "86414d52ad0b38f7ae1b6cc2e4edc8d82c08113c"
ARCHIVE = "e75938ec958d0b281a4ef814d101aa114b4badf0"
BASE = "c79b371afe7bc86f13d74b1bf77136a04864a9ab"
PREFIX = "cleanup/mo387302-checker-refresh-20261204/"
OVERVIEW = "cleanup/mo387302-batch-followthrough-20261204/README.md"
HOLDS = "verification/oma-publication/batch-holds.json"
PROOF = "proofs/mo-387302.lean"
EXPECTED = {
    PROOF: (79798, "b484307e75f0333c0fa455b5521ba1c58a18b105",
            "14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13"),
    "statements/mo-387302.lean":
        (1584, "249eb8342befa0abd40c8dda885e03a842af5fcb",
         "70519a54c107ab71ef738644650995b3ef3ea69ec6b2ee895488001b4523f76f"),
}
HISTORICAL = {
    "artifact/verdict.json":
        "4cc32d31ffc5bd903fef3b81410b18ae876a636fa5fc3b7f98c61ea0118f1ed1",
    "artifact/official-check.invocation.json":
        "6bb0d2ca7fce2b987c8626c3f1a33ac3e8b200bd4ceff50770a1e3a4847a1118",
    "artifact/compiler.json":
        "9c4e76cb41437b48a4e18d4a011eb66d7d950a7f2d2aa1ccfa2bef52d7e341cb",
    "independent-result-review.json":
        "da4328ce414e5aa7a90a060d69b9012565ecebbf37bdc19822a4d4a90f561a37",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_hash(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream-repo", type=Path, required=True)
    parser.add_argument("--archive-repo", type=Path, required=True)
    args = parser.parse_args()
    out = Path(__file__).resolve().parent
    commands = []
    captures = {}

    def git(repo, *argv):
        proc = subprocess.run(["git", *argv], cwd=repo, capture_output=True, check=False)
        commands.append({
            "argv": ["git", *argv], "cwd": str(repo.resolve()),
            "exit_code": proc.returncode,
            "stdout_bytes": len(proc.stdout), "stdout_sha256": digest(proc.stdout),
            "stderr_bytes": len(proc.stderr), "stderr_sha256": digest(proc.stderr),
        })
        if proc.returncode:
            raise RuntimeError(proc.stderr.decode(errors="replace"))
        return proc.stdout

    def capture(name):
        data = (out / name).read_bytes()
        captures[name] = {"bytes": len(data), "sha256": digest(data)}
        return json.loads(data)

    pr = capture("upstream-pr-179310.json")
    files = capture("upstream-pr-files-179310.json")
    main_ref = capture("canonical-main-ref.json")
    merge_meta = capture("upstream-merge-commit.json")
    main_meta = capture("canonical-main-commit.json")
    assert pr["number"] == 179310 and pr["merged"] is True and pr["state"] == "closed"
    assert pr["merged_at"] == "2026-12-12T00:43:45Z"
    assert pr["merge_commit_sha"] == MERGE and pr["head"]["sha"] == SUBMISSION
    assert pr["user"]["login"] == "tharunekam"
    assert pr["head"]["repo"]["full_name"] == "tharunekam/open-math-agents"
    assert pr["base"]["repo"]["full_name"] == "lefttosolve2/open-math-agents"
    assert pr["base"]["ref"] == "main" and pr["changed_files"] == 1
    assert len(files) == 1 and files[0]["filename"] == PROOF
    assert files[0]["status"] == "added" and files[0]["sha"] == EXPECTED[PROOF][1]
    assert main_ref["ref"] == "refs/heads/main" and main_ref["object"]["sha"] == CANONICAL
    assert merge_meta["sha"] == MERGE and main_meta["sha"] == CANONICAL
    assert [p["sha"] for p in merge_meta["parents"]] == [
        "c402d45437f2f11cb720807e8a6cdc48af5c9553", SUBMISSION]

    commit_bindings = []
    for label, commit, meta in [
        ("upstream_merge", MERGE, merge_meta),
        ("canonical_main_snapshot", CANONICAL, main_meta),
    ]:
        raw = git(args.upstream_repo, "cat-file", "commit", commit)
        assert git_hash("commit", raw) == commit
        headers = raw.split(b"\n\n", 1)[0].decode().splitlines()
        tree = next(x.removeprefix("tree ") for x in headers if x.startswith("tree "))
        parents = [x.removeprefix("parent ") for x in headers if x.startswith("parent ")]
        assert tree == meta["tree"]["sha"] and parents == [p["sha"] for p in meta["parents"]]
        local_name = label + "-commit.raw"
        (out / local_name).write_bytes(raw)
        commit_bindings.append({"label": label, "commit": commit, "tree": tree,
                                "parents": parents, "local_copy": local_name,
                                "bytes": len(raw), "sha256": digest(raw)})

    bindings = []
    for path, (size, expected_blob, expected_sha) in EXPECTED.items():
        bodies = []
        for label, commit, repo, source_path in [
            ("submitted_head", SUBMISSION, args.upstream_repo, path),
            ("upstream_merge", MERGE, args.upstream_repo, path),
            ("canonical_main_snapshot", CANONICAL, args.upstream_repo, path),
            ("historically_accepted_input", ARCHIVE, args.archive_repo, PREFIX + "artifact/inputs/" + path),
        ]:
            body = git(repo, "show", f"{commit}:{source_path}")
            blob = git(repo, "rev-parse", f"{commit}:{source_path}").decode().strip()
            assert len(body) == size and digest(body) == expected_sha
            assert blob == expected_blob == git_hash("blob", body)
            bodies.append(body)
            bindings.append({"label": label, "commit": commit, "path": source_path,
                             "git_blob": blob, "sha256": digest(body), "bytes": len(body)})
        assert all(body == bodies[0] for body in bodies)

    historical = {}
    decoded = {}
    for name, expected_sha in HISTORICAL.items():
        data = git(args.archive_repo, "show", f"{ARCHIVE}:{PREFIX}{name}")
        assert digest(data) == expected_sha
        local_name = "historical-" + Path(name).name
        (out / local_name).write_bytes(data)
        historical[name] = {"source_commit": ARCHIVE, "source_path": PREFIX + name,
                            "sha256": digest(data), "bytes": len(data), "local_copy": local_name}
        decoded[name] = json.loads(data)
    verdict = decoded["artifact/verdict.json"]
    invocation = decoded["artifact/official-check.invocation.json"]
    compiler = decoded["artifact/compiler.json"]
    review = decoded["independent-result-review.json"]
    assert verdict["verdict"] == "accepted" and verdict["errors"] == [] and verdict["ok"] is True
    assert verdict["polarity"] == "disproof" and verdict["theorem"] == "OMA.disproof"
    assert verdict["target"] == "type_of% @OMA.S_mo_387302.main"
    assert "[propext, Classical.choice, Quot.sound]" in verdict["log"]
    assert invocation["exit_code"] == 0 and invocation["timed_out"] is False
    assert invocation["argv"][:3] == ["bash", "tools/check.sh", PROOF]
    assert "version 4.33.1" in compiler["version"]
    assert compiler["sha256"] == "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
    assert review["status"] == "PASS" and review["run"]["run_id"] == 47254016635
    assert review["run"]["job_id"] == 144776630014
    assert review["source_bindings"]["proof"]["sha256"] == EXPECTED[PROOF][2]
    assert review["raw_verdict_sha256"] == HISTORICAL["artifact/verdict.json"]
    for name in ["official-check.stdout.log", "official-check.stderr.log"]:
        data = git(args.archive_repo, "show", f"{ARCHIVE}:{PREFIX}artifact/{name}")
        local_name = "historical-" + name
        (out / local_name).write_bytes(data)
        historical[name] = {"source_commit": ARCHIVE, "source_path": PREFIX + "artifact/" + name,
                            "sha256": digest(data), "bytes": len(data), "local_copy": local_name}

    overview = git(args.archive_repo, "show", f"{BASE}:{OVERVIEW}")
    holds = git(args.archive_repo, "show", f"{BASE}:{HOLDS}")
    assert PROOF not in json.loads(holds)["files"]
    receipt = {
        "schema_version": 1, "session_id": SESSION, "status": "MERGED", "audit_status": "PASS",
        "observed_at": datetime.now(timezone.utc).isoformat(),
        "problem": "mo-387302", "pull_request": 179310, "pull_request_url": pr["html_url"],
        "original_author": "tharunekam", "merged_at": pr["merged_at"],
        "submitted_head": SUBMISSION, "merge_commit": MERGE, "canonical_main_snapshot": CANONICAL,
        "proof_sha256": EXPECTED[PROOF][2], "proof_git_blob": EXPECTED[PROOF][1],
        "proof_bytes": EXPECTED[PROOF][0], "source_bindings": bindings,
        "git_commit_bindings": commit_bindings, "captured_api_metadata": captures,
        "historical_checker_evidence": historical, "historical_checker_invocation": invocation,
        "historical_checker_commit": review["checker"]["commit"],
        "historical_checker_run": review["run"],
        "prior_tracking": {
            "base_commit": BASE, "overview_path": OVERVIEW,
            "overview_sha256": digest(overview), "overview_bytes": len(overview),
            "hold_map_path": HOLDS, "hold_map_sha256": digest(holds),
            "hold_entry_present": False, "hold_map_change_required": False,
        },
        "verification_script_sha256": digest(Path(__file__).read_bytes()),
        "new_lean_execution": False,
        "limitations": [
            "This session confirms the upstream merge and exact source identity; it contributes no new mathematical proof or native checker run.",
            "The original historical checker files are preserved unchanged and retain their original scope and timestamps.",
            "Canonical source presence is pinned to the recorded main snapshot; no ancestry inference is made from a shallow checkout.",
            "The Git commit's creation time is distinct from GitHub's merged_at event timestamp.",
            "The current overview is reconciled; no publication hold entry existed for this proof, so the hold map is unchanged.",
        ],
        "commands": commands,
    }
    (out / "MERGED.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "source_bindings": len(bindings),
                      "commit_bindings": len(commit_bindings), "git_commands": len(commands),
                      "proof_sha256": EXPECTED[PROOF][2], "new_lean_execution": False,
                      "receipt": str(out / "MERGED.json")}))


if __name__ == "__main__":
    main()
