#!/usr/bin/env python3
"""Reconcile two already accepted A247824 receipts against immutable main bytes.

This reads Git and archived observations only. It does not run Lean, modify any
proof, submit a file, or claim completion of the remaining conjecture.
"""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
SESSION = "sess-20261214-0409-8738"
CLAIM = "f161d087284f93825e442852fce3e71b1f08f956"
ARCHIVE = "4db350377f756ad9bbbf6f2c501860ea41da3562"
AUDIT_PATH = "verification/session-da78/a247824-stock/independent-audit.json"
ENVELOPE = "c68ec99be93ef009c217c1ae"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--branch-repo", type=Path, required=True)
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--upstream-commit", required=True)
    args = parser.parse_args()
    assert len(args.upstream_commit) == 40
    claim = json.loads(git(args.branch_repo, "show", CLAIM + ":verification/session-8738/a247824-landing-reconciliation/claim.json"))
    assert claim["session_id"] == SESSION
    assert claim["scope"] == "a247824_two_landing_reconciliation_8738"
    archived_raw = git(args.branch_repo, "show", ARCHIVE + ":" + AUDIT_PATH)
    archived = json.loads(archived_raw)
    assert archived["source_commit"] == "e5709c00da10d68e81e052a4857f7bec623542e2"
    assert archived["authorship"] == "W854"
    assert (archived["run_id"], archived["job_id"], archived["artifact_id"]) == (48200728463, 147952080572, 16302151405)
    observation = json.loads((HERE / "live-envelope.json").read_bytes())
    envelope = observation["envelope"]
    assert envelope["id"] == ENVELOPE and envelope["handle"] == "tharunekam"
    live = {row["seq"]: row for row in envelope["receipts"]}
    assert set(live) == {69478, 69479, 69480}
    rows = []
    for expected in archived["source_binding_checks"]:
        seq, path = expected["receipt"], expected["path"]
        received = live[seq]
        assert received["path"] == path
        assert received["gitBlob"] == expected["git_blob"]
        assert received["sha256"] == expected["sha256"]
        tree_entry = git(args.upstream, "ls-tree", args.upstream_commit, "--", path).decode().strip()
        row = {"receipt": seq, "path": path, "archived_source": {k: expected[k] for k in ("bytes", "sha256", "git_blob")}}
        if seq in {69479, 69480}:
            assert received["state"] == "landed"
            assert tree_entry.startswith("100644 blob " + expected["git_blob"] + "\t")
            raw = git(args.upstream, "show", args.upstream_commit + ":" + path)
            actual = identity(raw)
            assert actual == row["archived_source"], path
            row.update({"status": "MERGED", "canonical_source": actual, "landing_commit": received["landed"], "exact_source_identity": True})
        else:
            assert seq == 69478 and not tree_entry
            assert received["state"] == "queued"
            assert received["reason"] == "waiting for a check alone: a check of it ran over its time limit"
            row.update({"status": "SUBMITTED_QUEUED", "canonical_path_present": False, "queue_reason": received["reason"], "new_filing_required": False})
        rows.append(row)
    assert {r["receipt"] for r in rows if r["status"] == "MERGED"} == {69479, 69480}
    report = {
        "session_id": SESSION,
        "scope": claim["scope"],
        "claim_commit": CLAIM,
        "status": "COMPLETED_RELEASED_METADATA_RECONCILIATION_ONLY",
        "observed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "upstream_repository": "lefttosolve2/open-math-agents",
        "upstream_commit": args.upstream_commit,
        "archived_audit": {"commit": ARCHIVE, "path": AUDIT_PATH, **identity(archived_raw)},
        "existing_accepted_source_commit": archived["source_commit"],
        "original_author": "W854",
        "live_envelope_observed_at_utc": observation["observed_at_utc"],
        "live_envelope_source_url": observation["source_url"],
        "live_envelope_file": identity((HERE / "live-envelope.json").read_bytes()),
        "source_results": rows,
        "proof_source_files_modified": [],
        "new_lean_execution": False,
        "new_workflow_or_submission": False,
        "original_publisher_preserved": True,
        "remaining_slope19_proved_upstream": False,
        "whole_conjecture_proved": False,
        "reproducer": identity(Path(__file__).read_bytes()),
    }
    (HERE / "archived-accepted-source-audit.json").write_bytes(archived_raw)
    (HERE / "completion.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
