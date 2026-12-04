#!/usr/bin/env python3
"""Extract an official verdict from the archived public Actions transcript.

This reads evidence only. It neither runs Lean nor recreates the original
verdict.json artifact, whose download was not needed for the observed result.
"""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
def sha(b):
    return hashlib.sha256(b).hexdigest()
def require(p, reason):
    if not p:
        raise ValueError(reason)
def main():
    wrapper = json.loads((HERE/"official-job-log.json").read_text())
    log = wrapper["log"]
    lines = log.splitlines()
    accepted = [l for l in lines if re.fullmatch(
        r"\d{4}-\d\d-\d\dT\S+Z accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound", l)]
    require(len(accepted) == 1, "Expected exactly one emitted accepted verdict")
    tested = "b81b605eaea4cb120f454e3af2a89470b1bc5c15"
    head = "21f4ba98cf6a9723e803a89cd7e85dee58693c23"
    base = "e496adbd5ed3c0d14c19592db930fe73b7ff31dc"
    require(any(l.endswith(tested) for l in lines), "Missing actual checkout SHA")
    require(f"Merge {head} into {base}" in log, "Unexpected checked merge parents")
    path = "proofs/arxiv-1804.07104.lean"
    require(any(l.endswith("A\t"+path) for l in lines), "Missing added proof path")
    require('tools/check.sh "$FILE" verdict.json || true' in log, "Missing checker invocation")
    require("Artifact ID 15352851061" in log, "Unexpected official artifact identity")
    jobs = json.loads((HERE/"official-job-metadata.json").read_text())["jobs"]
    matches = [j for j in jobs if j["id"] == wrapper["job_id"] and j["run_id"] == wrapper["run_id"]]
    require(len(matches) == 1, "Job identity mismatch")
    job = matches[0]
    require(job["conclusion"] == "success", "Official job failed")
    for name in ["Compile and audit axioms", "Fail unless accepted"]:
        require(any(s["name"] == name and s["conclusion"] == "success" for s in job["steps"]),
                "Missing successful official step: "+name)
    proof = (HERE/"proof.lean").read_bytes()
    require(sha(proof) == "563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d",
            "Canonical proof bytes differ")
    statement = (HERE/"statement.lean").read_bytes()
    require(sha(statement) == "c7f356fa36a6e6cc8b4a763c0c00736917c05dd5990f3c4a8ac0797eb1213f31",
            "Canonical statement bytes differ")
    receipt = {
        "receipt_type": "official_job_log_extract",
        "status": "official_checked",
        "verdict": "accepted",
        "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
        "target": "arxiv-1804.07104", "path": path,
        "repository": "lefttosolve2/open-math-agents", "pull_request": 140472,
        "workflow_run_id": wrapper["run_id"], "workflow_job_id": wrapper["job_id"],
        "official_log_url": wrapper["source_url"],
        "accepted_output_line": accepted[0],
        "tested_merge_commit": tested, "pr_head": head, "tested_base_commit": base,
        "canonical_merge_commit": "3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc",
        "canonical_merge_record": "canonical-input-receipt.json",
        "publication_status": "upstream_merged", "republication_required": False,
        "merged_proof_sha256": sha(proof),
        "merged_proof_git_blob": "6a24fe84c34a1e433256e6156f8ed5db9e25ab0b",
        "statement_sha256": sha(statement),
        "statement_git_blob": "ec1c06ce3f56984dbe8399cf1cdf4a58f8af0cb3",
        "statement_match_checked_to_merged": True,
        "statement_comparison_record": "statement-comparison-receipt.json",
        "axioms_allowed": ["propext", "Classical.choice", "Quot.sound"],
        "exact_used_axiom_array_in_log": None,
        "formal_conjectures_cache_key": "lean-mnt-v1-9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "original_verdict_artifact": {
            "id": 15352851061,
            "zip_sha256": "df9c0c4f1ed57ff150e5d04036ff52cde04234c1fcaa82bae8f823c417bcbed8",
            "downloaded": False
        },
        "raw_log_utf8_sha256": sha(log.encode()),
        "log_wrapper_sha256": sha((HERE/"official-job-log.json").read_bytes()),
        "job_metadata_sha256": sha((HERE/"official-job-metadata.json").read_bytes()),
        "extractor_sha256": sha(Path(__file__).read_bytes()),
        "new_local_lean_run": False,
        "statement_fidelity_and_novelty_community_review": "pending",
        "binding_scope": [
            "The transcript identifies the tested merge, its two parents, proof path and accepted output.",
            "The tested PR head equals the head in the independently retrieved merged PR metadata.",
            "The proof digest was measured from the canonical merged file; the job did not print a proof digest.",
            "The statement was fetched and compared at both tested and canonical merge commits.",
            "This receipt is an annotated extract, not a byte-for-byte copy of the uploaded verdict artifact."
        ]
    }
    (HERE/"verdict.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({"status": receipt["status"], "verdict": receipt["verdict"],
                      "publication_status": receipt["publication_status"],
                      "receipt_sha256":sha((HERE/"verdict.json").read_bytes()),
                      "proof_sha256":receipt["merged_proof_sha256"]}, indent=2))
if __name__ == "__main__":
    main()
