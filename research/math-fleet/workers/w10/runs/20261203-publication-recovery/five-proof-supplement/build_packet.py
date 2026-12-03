#!/usr/bin/env python3
"""Recover this packet from one immutable math-work archive commit.

Reads local Git objects only. It never publishes, checks Lean, or changes a ref.
Existing output files are accepted only when their bytes already match.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


ARCHIVE_COMMIT = "cd80cae64f9f635199170ad51af25df6f5541015"
ARCHIVE_REPO = "tharunekam/math-work"
RECOVERY = "verification/oma-recovery-20261203"
FOLLOWUP = RECOVERY + "/followup"
GREEN14 = FOLLOWUP + "/green14"


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def recover(source_repo: Path, output: Path) -> dict:
    def read(path: str) -> bytes:
        return subprocess.check_output(
            ["git", "-C", str(source_repo), "show", f"{ARCHIVE_COMMIT}:{path}"],
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
        )

    def put(path: str, raw: bytes) -> None:
        dest = output / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists() and dest.read_bytes() != raw:
            raise RuntimeError(f"Refusing to replace different output bytes: {path}")
        dest.write_bytes(raw)

    green_raw = read(GREEN14 + "/manifest.json")
    followup_raw = read(FOLLOWUP + "/manifest.json")
    recovery_raw = read(RECOVERY + "/manifest.json")
    original_body = read(FOLLOWUP + "/upstream-pr.md")
    green = json.loads(green_raw)
    followup = json.loads(followup_raw)
    recovered = json.loads(recovery_raw)
    indexed = {item["path"]: item for item in green["files"]}
    existing_paths = set(followup["submission"]["files"])
    candidates = [
        item for item in green["files"]
        if item["kernel"] == "accepted" and item["path"] not in existing_paths
    ]
    pending = [item for item in green["files"] if item["kernel"] != "accepted"]
    if len(candidates) != 5 or len(existing_paths) != 54 or len(pending) != 17:
        raise RuntimeError("Unexpected archive counts; review the selection before packaging")

    required = set()
    external = set()

    def walk(path: str) -> None:
        if path not in indexed:
            external.add(path)
            return
        if path in required:
            return
        item = indexed[path]
        if item["kernel"] != "accepted" or path not in existing_paths:
            raise RuntimeError(f"Prerequisite lacks accepted existing-batch evidence: {path}")
        required.add(path)
        walk(item["prerequisite"])

    for item in candidates:
        walk(item["prerequisite"])

    records = []
    for local_path, archive_path, raw in [
        ("source-records/green14-manifest.json", GREEN14 + "/manifest.json", green_raw),
        ("source-records/followup-manifest.json", FOLLOWUP + "/manifest.json", followup_raw),
        ("source-records/recovery-manifest.json", RECOVERY + "/manifest.json", recovery_raw),
        ("source-records/original-54-file-pr-body.md", FOLLOWUP + "/upstream-pr.md", original_body),
    ]:
        put(local_path, raw)
        records.append({
            "path": local_path, "archive_path": archive_path,
            "sha256": digest(raw), "bytes": len(raw), "git_blob": git_blob(raw),
        })

    def copy_entry(item: dict, role: str) -> dict:
        archive_source = GREEN14 + "/" + item["path"]
        source = read(archive_source)
        archive_receipt = GREEN14 + "/" + item["kernel_receipt"]
        receipt = read(archive_receipt)
        if digest(source) != item["sha256"]:
            raise RuntimeError(f"Archive source hash mismatch: {item['path']}")
        if digest(receipt) != item["kernel_receipt_sha256"]:
            raise RuntimeError(f"Archive receipt hash mismatch: {item['kernel_receipt']}")
        receipt_dest = "receipts/" + role + "/" + Path(item["kernel_receipt"]).name
        put(item["path"], source)
        put(receipt_dest, receipt)
        verdict = json.loads(receipt)
        result = {
            "path": item["path"], "role": role,
            "archive_path": archive_source, "sha256": digest(source),
            "git_blob": git_blob(source), "bytes": len(source),
            "target": item["target"], "prerequisite": item["prerequisite"],
            "lint_status": item["lint"], "kernel_status": item["kernel"],
            "checker_base": item["checker_base"],
            "archived_receipt_scope": {
                field: verdict.get(field)
                for field in ("type", "kind", "polarity", "theorem")
            },
            "receipt": {
                "path": receipt_dest, "archive_path": archive_receipt,
                "sha256": digest(receipt), "git_blob": git_blob(receipt), "bytes": len(receipt),
            },
            "already_in_54_file_batch": item["path"] in existing_paths,
        }
        return result

    proofs = [copy_entry(item, "proofs") for item in candidates]
    reductions = [copy_entry(indexed[path], "reductions") for path in sorted(required)]
    manifest = {
        "schema_version": 1,
        "kind": "archived_checked_proof_publication_supplement",
        "worker": {"id": "w10", "generation": 12, "run_id": "w10-20261203-publication-recovery"},
        "provenance": {
            "repository": ARCHIVE_REPO, "commit": ARCHIVE_COMMIT,
            "source_manifests": records,
            "recovery_method": "git show <immutable commit>:<archive path>; unchanged bytes",
        },
        "scope": {
            "new_proofs_created": 0,
            "fresh_lean_runs": 0,
            "previously_accepted_proofs_recovered": 5,
            "included_transitive_reductions": len(reductions),
            "green14_archive_accepted_files": green["kernel_counts"]["accepted"],
            "green14_archive_pending_files": len(pending),
            "existing_batch_files": len(existing_paths),
            "proposed_batch_files": len(existing_paths) + len(proofs),
            "statement": "Five previously accepted Green14 subtarget proofs are repackaged; no novel mathematical resolution, fresh kernel run, upstream acceptance, or merge is claimed.",
        },
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "max_lean_file_bytes": 524288,
        "submission": {
            "upstream_repository": "lefttosolve2/open-math-agents",
            "fork_repository": "tharunekam/open-math-agents",
            "fork_branch": followup["submission"]["fork_branch"],
            "expected_previous_fork_head": followup["submission"]["fork_head"],
            "canonical_base": followup["submission"]["canonical_base"],
            "canonical_verified_against": followup["submission"]["canonical_verified_against"],
            "existing_files": followup["submission"]["files"],
            "additional_files": [item["path"] for item in proofs],
            "proposed_files": sorted(existing_paths | {item["path"] for item in proofs}),
            "prior_publication_state": "The source manifest records a fork push and HTTP 502 on PR creation, with no PR found at its recorded checkpoint.",
            "current_publication_state": "Requires fresh exact-head, upstream PR, canonical-path, and pending-index reconciliation by the CLI publisher.",
            "publisher_pr_body": "publisher-pr-body.md",
            "mutations_performed_by_this_packet": [],
        },
        "separate_recovered_batch": {
            "fork_branch": recovered["upstream_batch"]["fork_branch"],
            "expected_fork_head": recovered["upstream_batch"]["head_sha"],
            "canonical_base": recovered["upstream_batch"]["base_sha"],
            "proof_count": recovered["upstream_batch"]["proof_count"],
            "scope": "Separate 21-file publication handoff; not included or modified in this supplement.",
        },
        "proofs": proofs,
        "prerequisite_reductions": reductions,
        "external_prerequisites": [
            {
                "path": path,
                "provider": "Canonical upstream checkout",
                "archive_comparison_base": green["canonical_comparison_base"],
                "included_in_packet": False,
                "required_action": "Resolve this registered parent and its canonical imports from the pinned or freshly verified upstream checkout; compare the inputs before relying on the archived checker receipts.",
            }
            for path in sorted(external)
        ],
        "excluded_pending": [
            {"path": item["path"], "target": item["target"], "prerequisite": item["prerequisite"], "kernel_status": item["kernel"]}
            for item in pending
        ],
    }
    put("manifest.json", (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode())
    body = original_body.decode("utf-8")
    if body.count("contains 54 Lean files") != 1:
        raise RuntimeError("Original PR description count has changed")
    body = body.replace("contains 54 Lean files", "contains 59 Lean files", 1)
    for item in proofs:
        problem = item["path"].removeprefix("proofs/").removesuffix(".lean")
        body += f"| `{item['path']}` | `{problem}` |\n"
    body += (
        "\n## Five-file publication supplement\n\n"
        "This prepared description extends the archived 54-file Green14/Erdős batch with five "
        "additional Green14 subtarget proofs that already have accepted checker receipts. "
        "The proof bytes and the eight transitive prerequisite reductions are unchanged from "
        f"`tharunekam/math-work` commit `{ARCHIVE_COMMIT}`. "
        "All eight prerequisite reductions are already among the original 54 files. "
        "Seventeen other archived Green14 sources still lack accepted kernel receipts and are excluded.\n\n"
        "The recovery step performed byte and receipt integrity checks; it did not create new proofs "
        "or perform a new Lean run. This is a batch of reductions and registered subtarget proofs, "
        "not a claim that 59 complete mathematical problems have been solved. The publisher must "
        "update the actual submitted head and current validation evidence after the required "
        "canonical/pending preflight. Upstream per-file acceptance and merge remain separate gates.\n"
    )
    put("publisher-pr-body.md", body.encode())
    return {"proofs": len(proofs), "prerequisite_reductions": len(reductions), "copied_receipts": len(proofs) + len(reductions), "manifest_sha256": digest((output / "manifest.json").read_bytes())}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(recover(args.source_repo.resolve(), args.output.resolve()), indent=2))


if __name__ == "__main__":
    main()
