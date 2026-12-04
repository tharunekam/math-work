#!/usr/bin/env python3
"""Compare existing checked artifacts with canonical Git bytes and public receipts.

This performs no Lean compilation and does not create or alter fleet claims.
"""
from datetime import datetime, timezone
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "audit/canonical_landings_20261204.json"
SPECS = [
    ("mo-485909", "894855b6e2254353064293dc"),
    ("oeis-a113917.R1.H2.R1.H1", "1a6c7eb47f050707c6683e37"),
    ("Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3", "ac1515d3d72153e50157a145"),
]


def now():
    return datetime.now(timezone.utc).isoformat()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


commands = []


def invoke(args, input_bytes=None):
    started = now()
    run = subprocess.run(args, cwd=ROOT, input=input_bytes, capture_output=True)
    commands.append({
        "argv": args, "cwd": str(ROOT), "started_at": started,
        "finished_at": now(), "exit_code": run.returncode,
        "stdin_utf8": input_bytes.decode() if input_bytes else None,
        "stdout_bytes": len(run.stdout), "stdout_sha256": sha256(run.stdout),
        "stderr_utf8": run.stderr.decode(errors="replace"),
    })
    if run.returncode:
        raise RuntimeError(f"Command exited {run.returncode}: {args!r}")
    return run.stdout


def main():
    result = {
        "schema_version": 1,
        "scope": "Reconcile existing accepted proofs with canonical byte identity and public signed landing receipts",
        "observed_at": now(),
        "fresh_lean_check_performed": False,
        "registry_mutated": False,
        "new_mathematical_authorship_claimed": False,
        "comparison_script_sha256": sha256(pathlib.Path(__file__).read_bytes()),
        "comparison_command": ["python3", str(pathlib.Path(__file__).resolve())],
        "python_version": sys.version,
        "git_version": invoke(["git", "--version"]).decode().strip(),
        "records": [],
    }
    result["upstream_head"] = invoke(["git", "-C", "open-math-agents", "rev-parse", "HEAD"]).decode().strip()
    result["math_work_head"] = invoke(["git", "-C", "math-work", "rev-parse", "HEAD"]).decode().strip()
    manifest_bytes = (ROOT / "math-work/verification/oma-publication/ready.json").read_bytes()
    result["ready_manifest_sha256"] = sha256(manifest_bytes)
    manifest = json.loads(manifest_bytes)
    sources = []
    for target, submission in SPECS:
        path = "proofs/" + target + ".lean"
        row = next(row for row in manifest["files"] if row["path"] == path)
        source = (ROOT / "math-work" / row["source"]).read_bytes()
        verdict_bytes = (ROOT / "math-work" / row["receipt"]).read_bytes()
        blob = invoke(["git", "-C", "open-math-agents", "rev-parse", result["upstream_head"] + ":" + path]).decode().strip()
        sources.append((target, submission, row, source, verdict_bytes, blob))
    raw_blobs = invoke(["git", "-C", "open-math-agents", "cat-file", "--batch"],
                       ("\n".join(row[-1] for row in sources) + "\n").encode())
    offset = 0
    for target, submission, row, source, verdict_bytes, blob in sources:
        boundary = raw_blobs.index(b"\n", offset)
        header = raw_blobs[offset:boundary].decode().split()
        if len(header) != 3 or header[0] != blob or header[1] != "blob":
            raise ValueError(f"Unexpected Git object header: {header!r}")
        size = int(header[2])
        canonical = raw_blobs[boundary + 1:boundary + 1 + size]
        offset = boundary + 1 + size
        if raw_blobs[offset:offset + 1] != b"\n":
            raise ValueError("Missing Git object separator")
        offset += 1
        receipt_url = "https://lefttosolve.com/api/submissions/" + submission
        public_bytes = invoke(["curl", "-fsSL", "--max-time", "30", receipt_url])
        public = json.loads(public_bytes)
        signed = next(r for r in public["receipts"] if r["path"] == row["path"])
        verdict = json.loads(verdict_bytes)
        markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", verdict.get("log", "")))
        audit = verdict["log"][markers[-1].end():].strip() if markers else ""
        reports = re.findall(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", audit)
        axioms = sorted(set(s.strip() for s in reports[0].split(",") if s.strip())) if len(reports) == 1 else None
        checks = {
            "literal_canonical_bytes_equal_archived_source": canonical == source,
            "canonical_git_blob_matches": git_blob(canonical) == blob == row["blob"],
            "canonical_sha256_matches": sha256(canonical) == row["sha256"],
            "archived_source_sha256_matches": sha256(source) == row["sha256"],
            "archived_verdict_sha256_matches": sha256(verdict_bytes) == row["receipt_sha256"],
            "original_verdict_accepts_exact_target": verdict.get("verdict") == "accepted" and verdict.get("problem") == target and verdict.get("theorem") == "OMA.solution" and verdict.get("ok") is True,
            "original_final_audit_has_only_allowed_axioms": axioms is not None and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"},
            "signed_receipt_is_landed": signed.get("state") == "landed" and bool(re.fullmatch(r"[0-9a-f]{40}", signed.get("landed", ""))),
            "signed_receipt_hashes_match_canonical_source": signed.get("gitBlob") == blob and signed.get("sha256") == sha256(canonical),
            "signed_receipt_identity_matches": public.get("handle") == "tharunekam" and public.get("id") == submission and signed.get("submission") == submission,
        }
        result["records"].append({
            "target": target, "path": row["path"], "canonical_head": result["upstream_head"],
            "canonical_git_blob": blob, "proof_sha256": sha256(canonical), "proof_bytes": len(canonical),
            "archive_source": row["source"], "archive_source_commit": row["source_commit"],
            "original_verdict_path": row["receipt"], "original_verdict_sha256": sha256(verdict_bytes),
            "original_verdict_utf8": verdict_bytes.decode(), "original_final_audit_axioms": axioms,
            "public_submission_url": receipt_url, "public_submission_sha256": sha256(public_bytes),
            "public_submission_utf8": public_bytes.decode(),
            "receipt_sequence": signed["seq"], "landing_commit_reported_by_public_receipt": signed["landed"],
            "checks": checks, "passed": all(checks.values()),
            "scope_limit": "Canonical proof bytes were compared at the observed main commit. The earlier landing commit is identified by the public receipt. Existing official checker evidence is reused unchanged; no fresh Lean compilation is asserted.",
        })
    if offset != len(raw_blobs):
        raise ValueError("Unexpected trailing Git batch output")
    result["commands"] = commands
    result["all_comparisons_passed"] = all(r["passed"] for r in result["records"])
    result["comparison_exit_code"] = 0 if result["all_comparisons_passed"] else 1
    result["finished_at"] = now()
    OUTPUT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"output": str(OUTPUT), "sha256": sha256(OUTPUT.read_bytes()),
                      "all_comparisons_passed": result["all_comparisons_passed"],
                      "targets": [{"target": r["target"], "passed": r["passed"], "landing_commit": r["landing_commit_reported_by_public_receipt"]} for r in result["records"]]}))
    return result["comparison_exit_code"]


if __name__ == "__main__":
    sys.exit(main())
