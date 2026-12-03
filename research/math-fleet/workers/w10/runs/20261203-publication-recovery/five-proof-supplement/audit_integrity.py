#!/usr/bin/env python3
"""Audit the recovered packet's bytes, receipts, scope, and dependency closure.

This uses only the Python standard library (and local Git with --source-repo).
It does not invoke Lean, access the network, publish, or change Git refs.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def blob_hash(raw: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def audit(root: Path, source_repo: Path | None = None) -> dict:
    manifest_raw = (root / "manifest.json").read_bytes()
    manifest = json.loads(manifest_raw)
    commit = manifest["provenance"]["commit"]
    checked_files = []

    def local(path: str) -> Path:
        rel = PurePosixPath(path)
        check(not rel.is_absolute() and ".." not in rel.parts, f"Unsafe package path: {path}")
        return root.joinpath(*rel.parts)

    def check_file(record: dict) -> bytes:
        raw = local(record["path"]).read_bytes()
        check(sha256(raw) == record["sha256"], f"SHA-256 mismatch: {record['path']}")
        check(len(raw) == record["bytes"], f"Size mismatch: {record['path']}")
        check(blob_hash(raw) == record["git_blob"], f"Git blob mismatch: {record['path']}")
        if source_repo is not None:
            archived = subprocess.check_output([
                "git", "-C", str(source_repo), "show", f"{commit}:{record['archive_path']}"
            ], env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
            check(raw == archived, f"Source-commit bytes differ: {record['path']}")
        checked_files.append(record["path"])
        return raw

    for record in manifest["provenance"]["source_manifests"]:
        check_file(record)
    green = json.loads(local("source-records/green14-manifest.json").read_bytes())
    followup = json.loads(local("source-records/followup-manifest.json").read_bytes())
    recovered = json.loads(local("source-records/recovery-manifest.json").read_bytes())
    indexed = {item["path"]: item for item in green["files"]}
    existing = set(followup["submission"]["files"])
    expected = {item["path"] for item in green["files"] if item["kernel"] == "accepted" and item["path"] not in existing}
    pending = {item["path"] for item in green["files"] if item["kernel"] != "accepted"}
    proofs = manifest["proofs"]
    reductions = manifest["prerequisite_reductions"]
    entries = {item["path"]: item for item in proofs + reductions}
    proof_paths = {item["path"] for item in proofs}
    reduction_paths = {item["path"] for item in reductions}
    check(len(proofs) == len(proof_paths) == len(expected) == 5, "Five distinct proof candidates required")
    check(proof_paths == expected, "Supplement differs from accepted-but-unsubmitted archive set")
    check(len(pending) == 17, "Expected 17 still-pending archive files")
    check({item["path"] for item in manifest["excluded_pending"]} == pending, "Pending exclusion list differs")
    check(not (proof_paths | reduction_paths) & pending, "Pending source included in packet")
    check(len(existing) == 54, "Existing batch is not the archived 54-file batch")
    check(not proof_paths & existing, "A supplement proof is already in the existing batch")
    check(reduction_paths <= existing, "A prerequisite reduction is not in the existing batch")
    check(len(entries) == len(proofs) + len(reductions), "Duplicate packet source paths")
    actual_lean_paths = {path.relative_to(root).as_posix() for path in root.rglob("*.lean")}
    check(actual_lean_paths == set(entries), "Packet has missing or undeclared Lean files")

    receipt_results = []
    allowed = set(manifest["allowed_axioms"])
    check(allowed == {"propext", "Classical.choice", "Quot.sound"}, "Unexpected allowed axiom set")
    for item in proofs + reductions:
        archive_item = indexed[item["path"]]
        check(archive_item["kernel"] == item["kernel_status"] == "accepted", f"Not accepted: {item['path']}")
        check(archive_item["lint"] == item["lint_status"] == "passed", f"Lint not passed: {item['path']}")
        check(archive_item["sha256"] == item["sha256"], f"Archive source binding differs: {item['path']}")
        check(archive_item["target"] == item["target"], f"Archive target differs: {item['path']}")
        check(archive_item["prerequisite"] == item["prerequisite"], f"Archive prerequisite differs: {item['path']}")
        check(archive_item["checker_base"] == item["checker_base"], f"Checker base differs: {item['path']}")
        check(archive_item["kernel_receipt_sha256"] == item["receipt"]["sha256"], f"Archive receipt binding differs: {item['path']}")
        source = check_file(item)
        check(len(source) <= manifest["max_lean_file_bytes"] == 524288, f"Source exceeds size gate: {item['path']}")
        receipt = json.loads(check_file(item["receipt"]))
        check(receipt.get("verdict") == "accepted" and receipt.get("ok") is True, f"Receipt not accepted: {item['path']}")
        check(receipt.get("errors") == [], f"Receipt contains errors: {item['path']}")
        for field, value in item["archived_receipt_scope"].items():
            check(receipt.get(field) == value, f"Receipt scope {field} mismatch: {item['path']}")
        for field in ("file", "target", "prerequisite"):
            wanted = item["path"] if field == "file" else item[field]
            check(receipt.get(field) == wanted, f"Receipt {field} mismatch: {item['path']}")
        axiom_matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", receipt.get("log", ""))
        check(bool(axiom_matches), f"Receipt missing axiom audit: {item['path']}")
        for match in axiom_matches:
            axioms = {word.strip() for word in match.split(",") if word.strip()}
            check(axioms <= allowed, f"Unapproved receipt axiom: {item['path']}")
        imports = set(re.findall(r"(?m)^import\s+(\S+)\s*$", source.decode("utf-8")))
        check(receipt.get("imports") in imports, f"Recorded prerequisite import absent: {item['path']}")
        if item["role"] == "proofs":
            check(receipt.get("type") == "step" and receipt.get("kind") == "known", f"Unexpected proof scope: {item['path']}")
            theorem_pattern = r"theorem\s+OMA\.solution\s*:\s*" + re.escape(item["target"]) + r"\s*:="
            check(bool(re.search(theorem_pattern, source.decode("utf-8"))), f"Exact final target not found: {item['path']}")
        receipt_results.append({"file": item["path"], "verdict": receipt["verdict"], "type": receipt.get("type"), "kind": receipt.get("kind"), "source_sha256": item["sha256"], "receipt_sha256": item["receipt"]["sha256"]})

    external = {item["path"] for item in manifest["external_prerequisites"]}
    visited = set()
    observed_external = set()

    def walk(path: str, chain: set[str]) -> None:
        check(path not in chain, f"Prerequisite cycle: {path}")
        if path not in entries:
            check(path in external, f"Undeclared external prerequisite: {path}")
            observed_external.add(path)
            return
        visited.add(path)
        walk(entries[path]["prerequisite"], chain | {path})

    for item in proofs:
        walk(item["prerequisite"], set())
    check(visited == reduction_paths, "Prerequisite closure is incomplete or includes unused reductions")
    check(observed_external == external, "External dependency list differs from actual closure")
    check(len(reductions) == 8 and len(external) == 1, "Expected eight archived reductions and one canonical parent")
    submission = manifest["submission"]
    check(submission["fork_branch"] == followup["submission"]["fork_branch"], "Fork branch mismatch")
    check(submission["expected_previous_fork_head"] == followup["submission"]["fork_head"], "Fork head provenance mismatch")
    check(set(submission["existing_files"]) == existing, "Existing file list differs")
    check(set(submission["additional_files"]) == proof_paths, "Additional file list differs")
    check(set(submission["proposed_files"]) == existing | proof_paths, "Proposed file list differs")
    check(len(submission["proposed_files"]) == 59, "Proposed batch must contain 59 distinct files")
    check(manifest["separate_recovered_batch"]["expected_fork_head"] == recovered["upstream_batch"]["head_sha"], "Separate batch head mismatch")
    body = local(submission["publisher_pr_body"]).read_text()
    body_paths = re.findall(r"(?m)^\| `((?:proofs|reductions)/[^`]+\.lean)` \|", body)
    check(len(body_paths) == len(set(body_paths)) == 59, "Publisher body needs exactly 59 unique file rows")
    check(set(body_paths) == existing | proof_paths, "Publisher body differs from proposed batch")
    check("contains 59 Lean files" in body and "contains 54 Lean files" not in body, "Publisher body count is stale")

    checksums = root / "SHA256SUMS"
    checksum_count = 0
    if checksums.exists():
        checksum_paths = set()
        for line in checksums.read_text().splitlines():
            wanted, path = line.split("  ", 1)
            check(path not in checksum_paths, f"Duplicate checksum entry: {path}")
            checksum_paths.add(path)
            check(sha256(local(path).read_bytes()) == wanted, f"Packet checksum mismatch: {path}")
            checksum_count += 1
        expected_static = {
            path.relative_to(root).as_posix()
            for path in root.rglob("*") if path.is_file()
            and path.relative_to(root).as_posix() not in {"SHA256SUMS", "integrity-audit.json"}
        }
        check(checksum_paths == expected_static, "Checksum list does not cover the fixed packet inventory")

    return {
        "kind": "archived_artifact_integrity_audit",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "ok": True,
        "source_repository": manifest["provenance"]["repository"],
        "source_commit": commit,
        "manifest_sha256": sha256(manifest_raw),
        "unchanged_source_commit_readback_performed": source_repo is not None,
        "files_checked_against_manifest": len(checked_files),
        "static_packet_checksums_verified": checksum_count,
        "recovered_proof_count": len(proofs),
        "included_prerequisite_count": len(reductions),
        "accepted_archived_receipts_checked": len(receipt_results),
        "excluded_pending_count": len(pending),
        "proposed_batch_file_count": len(submission["proposed_files"]),
        "external_prerequisites_not_resolved_by_this_audit": sorted(external),
        "fresh_lean_run": False,
        "upstream_publication_attempted": False,
        "limitation": "Byte, receipt, scope, and dependency audit only. Archived verdicts remain historical; canonical availability, live fork head, PR existence, current dependency compatibility, hosted acceptance, and merge require publisher verification.",
        "receipts": receipt_results,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--source-repo", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = audit(args.packet.resolve(), args.source_repo.resolve() if args.source_repo else None)
    report = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
