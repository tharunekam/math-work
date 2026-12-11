#!/usr/bin/env python3
"""Bind an existing public signed receipt to its preserved checked source."""
import argparse
import base64
import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGET = "reductions/oeis-a154258.R1.H2.R1.H2.R1.lean"
BLOB = "477cf6600da046c1543d55c1a7f18badc7afef40"
DIGEST = "985262b36e28fca4247196a9ef1f365f2840ceaff3a9e23557f34eef190c6884"
SUBMISSION = "5b1c72071989c0609f1e5acb"
SEQ = 76878


def require(value, message):
    if not value:
        raise RuntimeError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(name):
    return json.loads((HERE / name).read_bytes())


def capture(name):
    metadata = read(name + ".json")
    raw = (HERE / (name + ".body")).read_bytes()
    require(metadata["status"] == 200, "unsuccessful HTTP capture")
    require(len(raw) == metadata["bytes"] and sha(raw) == metadata["sha256"], "changed HTTP bytes")
    return json.loads(raw), metadata


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--canonical-repo", type=Path, required=True)
    parser.add_argument("--canonical-commit", required=True)
    args = parser.parse_args()
    earliest, earliest_meta = capture("earliest")
    log, log_meta = capture("receipt-log")
    envelope, envelope_meta = capture("submission")
    require(earliest["enabled"] is True and earliest["live"] is True, "queue mode")
    require(earliest["earliest"][TARGET]["seq"] == SEQ, "earliest receipt changed")
    require(earliest["earliest"][TARGET]["handle"] == "tharunekam", "queue author")
    require(envelope["id"] == SUBMISSION and envelope["handle"] == "tharunekam", "envelope identity")
    require(envelope["state"] == "live", "envelope mode")
    rows = [r for r in envelope["receipts"] if r["seq"] == SEQ]
    require(len(rows) == 1, "ambiguous target receipt")
    row = rows[0]
    require(row["path"] == TARGET and row["gitBlob"] == BLOB and row["sha256"] == DIGEST, "source identity")
    require(row["submission"] == SUBMISSION and row["handle"] == "tharunekam", "receipt identity")
    require(row["state"] == "queued", "captured disposition must be reported accurately")
    require(row["receivedAt"] == earliest["earliest"][TARGET]["receivedAt"], "receipt time mismatch")
    logs = [r for r in log["receipts"] if r["seq"] == SEQ]
    require(len(logs) == 1, "ambiguous receipt-log row")
    line = "r1 " + " ".join(str(row[k]) for k in
        ["seq", "receivedAt", "handle", "path", "gitBlob", "sha256", "submission", "sigDigest", "prevHash"])
    require(logs[0]["line"] == line, "receipt-log canonical line")
    require(sha(line.encode()) == row["entryHash"] == logs[0]["entryHash"], "receipt seal")
    candidate = (HERE / "candidate.lean").read_bytes()
    require(len(candidate) == 4966 and sha(candidate) == DIGEST, "candidate bytes")
    require(hashlib.sha1(f"blob {len(candidate)}\0".encode() + candidate).hexdigest() == BLOB, "candidate Git blob")
    file_line = f"file {TARGET} {BLOB} {DIGEST}"
    require([line for line in envelope["manifest"].splitlines() if line.startswith("file ")] == [file_line],
            "exact signed file manifest")
    require((HERE / "signed-manifest.txt").read_bytes() == envelope["manifest"].encode(), "saved manifest")
    require((HERE / "signature.asc").read_bytes() == envelope["signature"].encode(), "saved signature")
    raw_sig = base64.b64decode("".join(envelope["signature"].splitlines()[1:-1]), validate=True)
    require(raw_sig.startswith(b"SSHSIG") and sha(raw_sig) == row["sigDigest"], "signature digest")
    signature_record = read("signature-check.json")
    require(signature_record["namespace"] == "lefttosolve-submit" and signature_record["exit_code"] == 0,
            "signature verification record")
    for suffix in ["stdout", "stderr"]:
        require(sha((HERE / ("signature-check." + suffix)).read_bytes()) == signature_record[suffix + "_sha256"],
                "signature stream hash")
    signature_command = ["ssh-keygen", "-Y", "check-novalidate", "-n", "lefttosolve-submit", "-s", str(HERE / "signature.asc")]
    checked = subprocess.run(signature_command, input=envelope["manifest"].encode(), capture_output=True)
    require(checked.returncode == 0 and checked.stderr == b"", "signature does not verify")
    require(checked.stdout == (HERE / "signature-check.stdout").read_bytes(), "signature replay output")
    verdict = read("historical-verdict.json")
    require(verdict["file"] == TARGET and verdict["verdict"] == "accepted" and verdict["ok"] is True,
            "historical stock verdict")
    require(verdict["errors"] == [] and len(verdict["hypotheses"]) == 2, "historical reduction obligations")
    require("OMA guard: ok" in verdict["log"] and
            "[propext, Classical.choice, Quot.sound]" in verdict["log"], "historical guard and axioms")
    pr = read("pr-observation.json")
    require(pr["number"] == 220573 and pr["state"] == "closed" and pr["merged"] is False, "historical PR disposition")
    command = ["git", "-C", str(args.canonical_repo), "ls-tree", args.canonical_commit, "--", TARGET]
    canonical = subprocess.run(command, capture_output=True)
    require(canonical.returncode == 0 and canonical.stdout == b"" and canonical.stderr == b"", "target already on canonical main")
    report = {
        "session_id": "sess-20261211-2239-0366", "scope": "reconcile_signed_76878_0366",
        "status": "SUBMITTED_QUEUED", "target": TARGET, "receipt": row,
        "source": {"bytes": len(candidate), "git_blob": BLOB, "sha256": DIGEST,
                   "archive_commit": "d26f4496e76309ac8563822e7baacb8d5852f0cb",
                   "archive_path": "verification/a154258-220573/session-87e9/archive-48447680568/inputs/candidate/" + TARGET},
        "captures": {"earliest": earliest_meta, "receipt_log": log_meta, "submission": envelope_meta},
        "receipt_seal_verified": True, "whole_receipt_chain_verified": False,
        "signature_cryptographically_valid": True, "live_github_key_authorization_rechecked": False,
        "signature_command": signature_command, "signature_exit_code": checked.returncode,
        "canonical": {"commit": args.canonical_commit, "target_absent": True, "argv": command, "exit_code": canonical.returncode},
        "prior_pr": pr, "historical_stock_verdict": "accepted", "fresh_lean_run": False,
        "registered_H2_proved": False, "root_proved": False, "open_sieve_hypotheses": 2,
        "intake_accepted_count_is_not_a_lean_verdict": True,
        "next_action": "Follow existing receipt 76878 after a concrete disposition or canonical-tree change; preserve filing order and do not reopen or duplicate the retired PR."
    }
    (HERE / "RECONCILIATION.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "receipt": SEQ, "source_sha256": DIGEST,
                      "signature_exit_code": checked.returncode, "canonical_absent": True}))


if __name__ == "__main__":
    main()
