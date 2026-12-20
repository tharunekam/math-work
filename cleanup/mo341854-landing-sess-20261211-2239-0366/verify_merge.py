#!/usr/bin/env python3
"""Bind the already merged MO 341854 proof to its original accepted source.

This is a Git-source and historical-receipt audit, not a new Lean execution.
Fetch the immutable commits recorded below before running this script.
"""
import argparse
import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path

SESSION = "sess-20261211-2239-0366"
HEAD = "67a0d8a2ad041598284671e9e815b16821185c24"
MERGE = "89d4e8bdd6db18008345f1f169235ff881c4ca0d"
MAIN = "53bf711a4b57effd9b55e65033a669350c8a3fb5"
ARCHIVE = "0bed25fba637d9b55f7c886dda910616cb78a2ad"
PREFIX = "research/math-fleet/workers/w21/runs/w21-20261204t0607z/mo341854-run-47281526909/"
EXPECTED_PROOF = "dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c"
EXPECTED_STATEMENT = "fcc6235da321b489f1117aba299fcc55d77acaaaf9ab5c3cc411078eb4879a46"
EXPECTED_VERDICT = "873ed936bd5db163e095313a268c837a7cf120ee06b2c7947506b9b8fba1bba4"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream-repo", type=Path, required=True)
    parser.add_argument("--archive-repo", type=Path, required=True)
    args = parser.parse_args()
    out = Path(__file__).resolve().parent
    commands = []

    def git(repo, *argv):
        proc = subprocess.run(["git", *argv], cwd=repo, capture_output=True, check=False)
        commands.append({
            "argv": ["git", *argv], "cwd": str(repo.resolve()),
            "exit_code": proc.returncode,
            "stdout_bytes": len(proc.stdout), "stdout_sha256": sha256(proc.stdout),
            "stderr_bytes": len(proc.stderr), "stderr_sha256": sha256(proc.stderr),
        })
        if proc.returncode != 0:
            raise RuntimeError(proc.stderr.decode(errors="replace"))
        return proc.stdout

    raw = (out / "upstream-pr-177886.json").read_bytes()
    pr = json.loads(raw)
    assert pr["number"] == 177886
    assert pr["state"] == "closed" and pr["merged"] is True
    assert pr["merged_at"] == "2026-12-09T02:21:05Z"
    assert pr["merge_commit_sha"] == MERGE and pr["head"]["sha"] == HEAD
    assert pr["user"]["login"] == "tharunekam"
    assert pr["changed_files"] == 1

    bindings = []
    for path, expected, expected_bytes in [
        ("proofs/mo-341854.lean", EXPECTED_PROOF, 41359),
        ("statements/mo-341854.lean", EXPECTED_STATEMENT, 3695),
    ]:
        bodies = []
        for label, commit, repo, source_path in [
            ("submitted_head", HEAD, args.upstream_repo, path),
            ("upstream_merge", MERGE, args.upstream_repo, path),
            ("canonical_main_snapshot", MAIN, args.upstream_repo, path),
            ("historically_accepted_input", ARCHIVE, args.archive_repo, PREFIX + "inputs/" + path),
        ]:
            body = git(repo, "show", f"{commit}:{source_path}")
            blob = git(repo, "rev-parse", f"{commit}:{source_path}").decode().strip()
            assert len(body) == expected_bytes and sha256(body) == expected
            assert blob == git_blob(body)
            bodies.append(body)
            bindings.append({"label": label, "commit": commit, "path": source_path,
                             "git_blob": blob, "sha256": sha256(body), "bytes": len(body)})
        assert all(body == bodies[0] for body in bodies)

    historical = {}
    for name in ["verdict.json", "official-check.invocation.json", "compiler.json", "independent-review.json"]:
        data = git(args.archive_repo, "show", f"{ARCHIVE}:{PREFIX}{name}")
        local = "historical-" + name
        (out / local).write_bytes(data)
        historical[name] = {"source_commit": ARCHIVE, "source_path": PREFIX + name,
                            "sha256": sha256(data), "bytes": len(data), "local_copy": local}

    verdict = json.loads((out / "historical-verdict.json").read_bytes())
    assert historical["verdict.json"]["sha256"] == EXPECTED_VERDICT
    assert verdict["verdict"] == "accepted" and verdict["errors"] == []
    assert verdict["theorem"] == "OMA.solution"
    assert verdict["target"] == "type_of% @OMA.S_mo_341854.main"
    assert "[propext, Classical.choice, Quot.sound]" in verdict["log"]
    invocation = json.loads((out / "historical-official-check.invocation.json").read_bytes())
    assert invocation["exit_code"] == 0 and invocation["timed_out"] is False
    for name in ["official-check.stdout.log", "official-check.stderr.log"]:
        stream = git(args.archive_repo, "show", f"{ARCHIVE}:{PREFIX}{name}")
        assert stream == b""
        historical[name] = {"source_commit": ARCHIVE, "source_path": PREFIX + name,
                            "sha256": sha256(stream), "bytes": 0}

    receipt = {
        "schema_version": 1, "session_id": SESSION,
        "status": "MERGED", "audit_status": "PASS",
        "observed_at": datetime.now(timezone.utc).isoformat(),
        "problem": "mo-341854", "pull_request": 177886,
        "pull_request_url": pr["html_url"], "author": "tharunekam",
        "merged_at": pr["merged_at"], "merge_commit": MERGE,
        "submitted_head": HEAD, "canonical_main_snapshot": MAIN,
        "pr_metadata_sha256": sha256(raw),
        "proof_sha256": EXPECTED_PROOF, "proof_git_blob": "27be221169753ea9af86f3c5033851d19e3ec38a",
        "source_bindings": bindings, "historical_checker_evidence": historical,
        "historical_checker_invocation": invocation,
        "new_lean_execution": False,
        "limitations": [
            "This session confirms the recorded upstream merge and exact byte identity; it does not claim a new proof or compiler run.",
            "The canonical observation is pinned to the recorded main commit. Historical checker files remain unchanged.",
            "GitHub merge metadata and canonical source presence are verified separately; no shallow-history ancestry inference is required.",
        ],
        "commands": commands,
    }
    (out / "MERGED.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "source_bindings": len(bindings),
                      "git_commands": len(commands), "proof_sha256": EXPECTED_PROOF,
                      "receipt": str(out / "MERGED.json")}))


if __name__ == "__main__":
    main()
