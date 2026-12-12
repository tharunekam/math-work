#!/usr/bin/env python3
"""Bind an authenticated Outer61 actual-fork result to immutable worker provenance.

This reads existing files and emits a review to stdout. It never runs Lean,
executes trace content, changes the source, or substitutes an acceptance verdict.
"""
from __future__ import annotations
import argparse
import datetime
import json
from pathlib import Path
import re
from outer61_common import HERE, load_binding, load_pins, read_json, reconstruct_layout, require, sha, verify_bytes, verify_connector_file, git_blob

def review(root, binding_path, initial_archive):
    pins, binding = load_pins(), load_binding(binding_path)
    archive = root / "archive"
    receipt = read_json(archive / "receipt.json")
    manifest = read_json(archive / "candidate-manifest.json")
    auth = read_json(root / "archive-authentication.json")
    parsed = read_json(root / "stock-parsed.json")
    run = read_json(root / "run-metadata.json")
    jobs = read_json(root / "jobs-metadata.json")
    require(auth["authentication"] == "PASS" and auth["verification_mode"] == pins["verification_mode"], "Archive not authenticated in actual-fork mode")
    require(auth["run_id"] == run["id"] == binding["run_id"], "Run ID mismatch")
    require(auth["job_id"] == binding["job_id"], "Archive binding job mismatch")
    require(auth["worker_head"] == run["head_sha"] == binding["worker_head"], "Worker mismatch")
    require(run["path"] == pins["workflow"]["path"], "Wrong workflow path")
    require(run["run_attempt"] == binding["run_attempt"] and run["event"] == "push", "Wrong run attempt/event")
    require(run["status"] == "completed", "Run is not complete")
    require(jobs["total_count"] == len(jobs["jobs"]) == 1, "Unexpected number of jobs")
    job = jobs["jobs"][0]
    require(job["id"] == binding["job_id"] and job["run_id"] == binding["run_id"] and job["head_sha"] == binding["worker_head"], "Wrong job")
    require(job["name"] == pins["workflow_job_key"] and job["status"] == "completed", "Wrong/incomplete job")
    worker_files = {}
    for name in ["workflow","driver","manifest","source"]:
        record = read_json(root / "audit" / (name + "-immutable-readback.json"))
        expected_url = "https://github.com/tharunekam/math-work/blob/" + binding["worker_head"] + "/" + pins[name]["path"]
        require(record["display_url"] == expected_url, "File readback is not at the pinned worker: " + name)
        worker_files[name] = verify_connector_file(record,pins[name],"Immutable " + name)
    require(worker_files["manifest"] == (archive / "candidate-manifest.json").read_bytes(), "Archived manifest differs from worker")
    require(worker_files["source"] == (archive / "submission.lean").read_bytes(), "Archived source differs from worker")
    initial_source = (initial_archive / "submission.lean").read_bytes()
    verify_bytes(initial_source,pins["source"],"Initially accepted source")
    require(initial_source == worker_files["source"], "Actual fork source differs from the initially accepted source")
    initial_receipt_raw = (initial_archive / "receipt.json").read_bytes()
    require(sha(initial_receipt_raw) == pins["initial_stock_acceptance"]["receipt_sha256"], "Initial receipt SHA256 mismatch")
    initial_receipt = json.loads(initial_receipt_raw)
    require(initial_receipt["worker_head"] == pins["initial_stock_acceptance"]["worker_commit"] and initial_receipt["exit_code"] == 0 and initial_receipt["verdict"]["ok"] is True and initial_receipt["verdict"]["verdict"] == "accepted", "Initial acceptance binding mismatch")
    require(receipt["verification_mode"] == pins["verification_mode"] == "submission_replay", "Actual replay mode required")
    require(receipt["submission_repository"] == pins["submission_repository"], "Actual fork repository mismatch")
    require(receipt["submission_commit"] == receipt["tested_commit"] == pins["submission_commit"], "Actual tested fork commit mismatch")
    require(receipt["expected_clean_tree"] == receipt["tested_tree"] == pins["expected_clean_tree"], "Actual tested fork tree mismatch")
    require(auth["actual_fork_bound_before_and_after"] and auth["actual_fork_binding"] == receipt["submission_binding"], "Actual fork archive authentication missing")
    actual = read_json(HERE / "fork-immutable-readbacks.json")
    require(actual["repository"] == pins["submission_repository"], "Wrong direct fork repository")
    require(actual["commit"]["sha"] == pins["submission_commit"] and actual["commit"]["tree"]["sha"] == pins["expected_clean_tree"] == actual["root_tree"]["sha"], "Direct actual fork identities mismatch")
    require([x["sha"] for x in actual["commit"]["parents"]] == [pins["upstream_base"]], "Actual fork does not have the sole canonical parent")
    comparison = actual["compare"]
    proof_path = "proofs/" + pins["target"] + ".lean"
    require(comparison["status"] == "ahead" and comparison["total_commits"] == 1 and len(comparison["files"]) == 1, "Actual fork is not an exact one-file addition")
    changed = comparison["files"][0]
    require(changed["filename"] == proof_path and changed["status"] == "added" and changed["sha"] == pins["source"]["git_blob"] and not changed.get("previous_filename"), "Wrong actual fork diff")
    require(actual["source"]["display_url"] == "https://github.com/" + pins["submission_repository"] + "/blob/" + pins["submission_commit"] + "/" + proof_path, "Wrong immutable fork source route")
    direct_fork_source = verify_connector_file(actual["source"],pins["source"],"Direct immutable fork source")
    require(direct_fork_source == worker_files["source"], "Direct fork source differs from tested source")
    canonical = read_json(HERE / "canonical-base-readbacks.json")
    require(canonical["canonical_base"] == canonical["commit"]["sha"] == pins["upstream_base"], "Canonical readback base mismatch")
    require(canonical["commit"]["tree"]["sha"] == canonical["root_tree"]["sha"], "Canonical root tree mismatch")
    require(not any(canonical[k].get("truncated") for k in ["root_tree","tools_tree","data_tree"]), "Truncated canonical tree")
    root_entries = {x["path"]:x for x in canonical["root_tree"]["tree"]}
    require(root_entries["tools"]["sha"] == canonical["tools_tree"]["sha"] and root_entries["data"]["sha"] == canonical["data_tree"]["sha"], "Canonical subtree linkage mismatch")
    require(not actual["root_tree"].get("truncated"), "Truncated direct fork root tree")
    fork_entries = {x["path"]:x for x in actual["root_tree"]["tree"]}
    require(set(root_entries) == set(fork_entries), "Actual fork changed root paths")
    require(all((x["mode"],x["type"],x["sha"]) == (fork_entries[name]["mode"],fork_entries[name]["type"],fork_entries[name]["sha"]) for name,x in root_entries.items() if name != "proofs"), "Actual fork changed a root object besides proofs")
    require(root_entries["tools"]["sha"] == pins["canonical_objects"]["tools"], "Actual binding canonical tools tree mismatch")
    canonical_blobs = {"tools/" + x["path"]:x["sha"] for x in canonical["tools_tree"]["tree"] if x["type"] == "blob"}
    canonical_blobs["data/catalog.json"] = next(x["sha"] for x in canonical["data_tree"]["tree"] if x["path"] == "catalog.json")
    require(all(canonical_blobs[name] == row["git_blob"] for name,row in pins["trusted_inputs"].items()), "Trusted checker not canonical")
    prerequisite = canonical["parent_import"]
    require(prerequisite["sha"] == pins["expected_import_git_blob"], "Canonical prerequisite changed")
    verify_bytes(prerequisite["content"].encode("utf-8"),pins["prerequisite"],"Canonical prerequisite source")
    require(prerequisite["display_url"] == "https://github.com/lefttosolve2/open-math-agents/blob/" + pins["upstream_base"] + "/" + pins["expected_import_path"], "Wrong canonical prerequisite ref/path")
    absence = canonical["exact_proof_absence"]
    require(absence["isError"] and absence["structuredContent"]["error_code"] == "NOT_FOUND", "Pinned canonical proof absence not recorded")
    log_bytes = (root / "job.log").read_bytes()
    log = log_bytes.decode("utf-8")
    normalized = "\n".join(re.sub(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z ?", "", line) for line in log.splitlines())
    start, end = pins["receipt_markers"]
    require(normalized.count(start) == normalized.count(end) == 1, "Ambiguous raw workflow receipt")
    from_log = json.loads(normalized.split(start,1)[1].split(end,1)[0])
    require(from_log == receipt, "Raw workflow receipt differs from ZIP")
    require(auth["official_verdict"] == parsed["official_verdict"] == receipt["verdict"], "Review/parser/verdict mismatch")
    require(parsed["bindings"]["external_source_pin_verified"] and parsed["bindings"]["candidate_sha256"] == pins["source"]["sha256"], "Parser source binding mismatch")
    trace = parsed["trace_metadata"]
    guard_command = "#oma_guard proof " + pins["theorem"] + " " + pins["expected_target"]
    require(trace["guard_command"] == guard_command and trace["theorem"] == pins["theorem"], "Wrong statement guard")
    require(trace["submitted_file"] == "proofs/" + pins["target"] + ".lean", "Wrong trace submission")
    require(re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}",trace["nonce"]), "Wrong nonce shape")
    layout = reconstruct_layout((archive / "submission.lean").read_bytes(),
                                (HERE / "canonical-oma_guard.lean").read_bytes(),
                                guard_command,trace["nonce"],pins["theorem"])
    require(layout["source_newlines"] == layout["source_splitlines"] == pins["frozen_source_lines"], "Frozen source line count changed")
    require(layout["import_count"] == pins["frozen_source_imports"], "Frozen import count changed")
    for field in ["guard_insertion_after_line","guard_inserted_lines","source_line_mapping_threshold"]:
        require(trace[field] == layout[field], "Dynamic source layout mismatch: " + field)
    require(trace["audit_line"] == layout["expected_generated_lines"]["axioms"], "Dynamic axiom line mismatch")
    observations = parsed["audit_observations"]
    require(observations["expected_generated_lines"] == layout["expected_generated_lines"], "Parser audit positions differ from text reconstruction")
    severity = parsed["summary"]["severity_counts"]
    warnings = [record for record in parsed["records"] if (record.get("message") or {}).get("severity") == "warning"]
    verdict = receipt["verdict"]
    accepted = receipt["exit_code"] == 0 and verdict.get("ok") is True and verdict.get("verdict") == "accepted"
    if accepted:
        require(run["conclusion"] == job["conclusion"] == "success", "Accepted receipt but workflow/job failed")
        require(all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]), "An accepted run step failed or skipped")
        require(parsed["summary"]["unparsed_record_count"] == 0 and severity.get("error",0) == 0, "Accepted result has errors or unparsed diagnostics")
        require(trace["lean_exit_code"] == trace["checker_exit_code"] == 0 and trace["stock_axiom_scan_result"] == "OK", "Accepted result lacks successful stock axiom scan")
        require(len(observations["position_bound_guard_indices"]) == len(observations["position_bound_nonce_indices"]) == 1, "Ambiguous position-bound guard/nonce")
        require(len(observations["report_shaped_indices_after_unique_nonce"]) == 1 and observations["position_bound_axiom_report_index"] is not None, "Missing position-bound axiom report")
        require(observations["reported_axioms"] is not None and observations["reported_axioms_outside_stock_allowlist"] == [], "Forbidden/missing axiom report")
    stock = [x for x in receipt["commands"] if x["name"].startswith("stock-check")][-1]
    return {
        "session_id":pins["session_id"], "reviewer":"h3_replay_auth",
        "reviewed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "verdict":"PASS_AUTHENTICATED_STOCK_ACCEPTANCE" if accepted else "AUTHENTICATED_OFFICIAL_NONACCEPTANCE",
        "verification_mode":pins["verification_mode"], "run_id":run["id"], "job_id":job["id"],
        "actual_fork_binding":receipt["submission_binding"], "actual_fork_bound_before_and_after":True,
        "initial_source_byte_equal":True, "initial_receipt_sha256":sha(initial_receipt_raw),
        "run_url":run["html_url"], "run_attempt":binding["run_attempt"], "worker_head":binding["worker_head"],
        "workflow_conclusion":run["conclusion"], "job_conclusion":job["conclusion"],
        "base_commit":pins["upstream_base"], "source_checkpoint":pins["source_checkpoint"],
        "tested_commit":receipt["tested_commit"], "tested_tree":receipt["tested_tree"],
        "source_sha256":pins["source"]["sha256"], "source_bytes":pins["source"]["bytes"], "proof_blob":pins["source"]["git_blob"],
        "manifest_sha256":pins["manifest"]["sha256"], "artifact_id":auth["artifact_id"],
        "zip_sha256":auth["zip_sha256"], "zip_bytes":auth["zip_bytes"],
        "zip_regular_members":auth["zip_regular_members"], "indexed_members":auth["indexed_members"],
        "official_exit_code":receipt["exit_code"], "official_verdict":verdict,
        "stock_command":stock["command"], "stock_seconds":stock["seconds"],
        "canonical_prebuild_retry_used":any(x["name"] == "canonical-prebuild" for x in receipt["commands"]),
        "all_commands_exit_zero":all(x["exit_code"] == 0 for x in receipt["commands"]),
        "lean_version":receipt["lean_version"].strip(), "formal_commit":pins["formal_commit"], "mathlib_commit":pins["mathlib_commit"],
        "raw_job_log_sha256":sha(log_bytes), "raw_job_log_receipt_equals_archive_receipt":True,
        "immutable_worker_source_manifest_workflow_driver_verified":True,
        "trusted_inputs_bound_to_canonical_base_trees":True, "trusted_inputs_unchanged":True,
        "source_layout":layout, "trace_metadata":trace, "audit":observations,
        "errors":severity.get("error",0), "warnings":severity.get("warning",0), "warnings_detail":warnings,
        "information":severity.get("information",0),
        "scope":[
            "This run checks the actual published fork commit with one added regular proof and its sole canonical parent.",
            "The actual fork, source bytes, canonical objects and before/after bindings are all authenticated.",
            "Acceptance is taken only from the unchanged official stock verdict.",
            "Warnings are reported without being hidden or relabeled as errors.",
            "No PR, merge, leaderboard credit, remote mutation, or checker launch is claimed by this review."
        ],
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run_directory",type=Path)
    parser.add_argument("--binding",required=True,type=Path)
    parser.add_argument("--initial-archive",required=True,type=Path)
    args = parser.parse_args()
    print(json.dumps(review(args.run_directory,args.binding,args.initial_archive),indent=2))

if __name__ == "__main__":
    main()
