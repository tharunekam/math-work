#!/usr/bin/env python3
"""Data-only semantic/source review of the actual E128 final audit report.

No original receipt archive is downloaded, no archived code is loaded, and no
proof or receipt authenticator is executed. The parent independently binds the
hosted transport; this reviewer recomputes the final report's source/contract,
24-shard and imported-object metadata relationships from the genuine small ZIP.
"""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import io
import json
from pathlib import Path
import re
import zipfile


BASE = Path(__file__).resolve().parents[2]
ACTUAL = BASE / "actual/run-49292684017-1"
OUTPUT = Path(__file__).with_name("actual-final-source-scope-review.json")
SOURCE = "f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c"
TREE = "f92fd0bb21e6f80529a1d83eb52ae81f64b833d5"
ACTIVATION = "557df7a130380f9fa441082580f8239fcf2c6bf9"
CONTRACT_NAMES = ["E128Expected46fb." + n for n in ["literal_core_mask", "exact_donor", "exact_registered_donor", "exact_rows", "exact_transfer"]]


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def bound(value):
    return {key: value[key] for key in ["bytes", "sha256", "git_blob"]}


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)


def main():
    if OUTPUT.exists():
        raise FileExistsError("The actual review must not overwrite earlier evidence")
    checks, observations = [], {}
    def require(value, description):
        checks.append({"check": description, "passed": bool(value)})
        if not value:
            raise ValueError(description)
    result = {"schema_version": 1, "reviewer": "/root/audit_index", "session_id": "sess-20261214-0607-026b",
              "scope": "d2_full_receipt_closeout_026b", "created_at_utc": datetime.now(timezone.utc).isoformat(),
              "status": "REJECTED_ACTUAL_FINAL_SOURCE_SCOPE_REVIEW", "complete": False}
    try:
        archive_raw = (ACTUAL / "artifact.zip").read_bytes()
        require(len(archive_raw) == 1345389 and hashlib.sha256(archive_raw).hexdigest() == "ec075499cb4dd90146ad2e9e9ab39ac4b902dc2551e331ab855186bb6485f705", "Exact genuine small hosted archive bytes")
        outer_raw = (ACTUAL / "outer-authentication.json").read_bytes()
        require(len(outer_raw) == 646316 and hashlib.sha256(outer_raw).hexdigest() == "9bbb2b63f1356ec33b933c294c4764ca6d2cb4845a0ed9922ef5c2934c229084", "Exact completed parent outer-authentication report")
        outer = parse(outer_raw)
        require(outer["complete"] is True and outer["exit_code"] == 0 and outer["checked_count"] == len(outer["checks"]) == 4834 and outer["failed_checks"] == [] and all(c["passed"] is True for c in outer["checks"]), "Actual parent outer pass is complete with4834 passed checks")
        require(outer["actual_run"]["id"] == 49292684017 and outer["actual_run"]["job_id"] == 151663924591 and outer["actual_run"]["workflow_id"] == 453573856 and outer["audit_activation_commit"] == "5dc514b90858320a1bee529254ed57f1e80a48ef", "Actual audit identity, without substituting the original proof run")
        require(outer["reader"]["sha256"] == "8c5904c831f1ea0a5540a6bbf59047e130cc8cf557d63849c4c2c46e630b4fe9", "Parent executed the exact independently reviewed outer reader")
        selected = {}
        with zipfile.ZipFile(io.BytesIO(archive_raw)) as archive:
            infos = archive.infolist()
            require(len(infos) == 288 and len({i.filename for i in infos}) == 288, "Actual small ZIP member identity")
            paths = ["AUDIT_OUTPUT_MANIFEST.json", "provenance/original-plan.json", "metadata/artifacts.json", "metadata/run.json", "metadata/final-metadata.json", "readers/final/receipt-authentication.json"]
            paths += [f"readers/s{i:02d}/receipt-authentication.json" for i in range(24)]
            for path in paths:
                selected[path] = archive.read(path)  # Selected members' native ZIP CRC checks.
        manifest = parse(selected["AUDIT_OUTPUT_MANIFEST.json"])
        manifest_rows = {row["path"]: row for row in manifest["files"]}
        require(len(manifest_rows) == len(manifest["files"]), "Actual uploaded inventory has unique file identities")
        require(all(binding(raw) == bound(manifest_rows[path]) for path, raw in selected.items() if path != "AUDIT_OUTPUT_MANIFEST.json"), "All selected semantic inputs equal their complete uploaded manifest bindings")
        raw = selected["readers/final/receipt-authentication.json"]
        final = parse(raw)
        require(binding(raw) == outer["final_receipt_report"] and len(raw) == 16288646 and hashlib.sha256(raw).hexdigest() == "95bb09e4b77c56edb2fa4e3a79bba8ad617621a64fd0d1721fc4aba65fbf3d2e", "Exact actual final report bound by parent outer pass")
        require(final["status"] == "AUTHENTICATED_ORIGINAL_D2_DONOR_ROWS_RECEIPTS_NO_NEW_OBJECT_BODY_REHASH" and final["complete"] is True and final["exit_code"] == 0 and final["require_pass_requested"] is True, "Actual final reader success requires complete original receipt gates")
        require(final["checked_count"] == len(final["checks"]) == 73100 and final["failed_checks"] == [] and all(c["passed"] is True for c in final["checks"]), "All73100 actual final-reader checks passed")
        require(final["reader"]["sha256"] == "34f2dcfb87ea464064edc963bc2344fd544d7bade9329352da359dbfb847b30b", "Actual final reader is exact peer-approved source")
        require(final["source_commit"] == SOURCE and final["source_tree"] == TREE and final["original_run"] == {"activation": ACTIVATION, "archive_job": 151556251296, "assembly_job": 151545443928, "attempt": 1, "id": 49250059132, "successful_jobs": 26, "workflow_id": 453243960}, "Original proof source/tree/run/jobs remain exact")
        plan_raw = selected["provenance/original-plan.json"]
        require(plan_raw == (BASE / "eligibility/plan-full-d2.json").read_bytes() and binding(plan_raw) == final["plan"] and binding(plan_raw)["sha256"] == "ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4", "Actual original plan equals immutable pre-audit plan")
        plan = parse(plan_raw)
        request_raw = (BASE / "eligibility/assembly-request.json").read_bytes()
        request = parse(request_raw)
        require(binding(request_raw) == bound(plan["assembly"]["request"]) and binding(request_raw) == final["final_proof_authentication"]["request"], "Original assembly request is byte-bound into actual final proof report")
        require(request["source_commit"] == SOURCE and request["source_tree"] == TREE and plan["source_commit"] == SOURCE and plan["source_tree"] == TREE, "Unchanged mathematical source identity across plan/request/actual proof")
        contract_raw = (BASE / "eligibility/E128Expected46fb.lean").read_bytes()
        require(binding(contract_raw)["sha256"] == "9a3c149348948035b8b45e4872e83688bc7260e3f54c2e1ca882df76f6c07653" and contract_raw == request["contract"]["content"].encode(), "Exact original expanded five-contract text retained")
        require(binding(contract_raw) == bound(final["final_literal_contract"]) == bound(request["contract"]), "Actual compiled literal contract identifies original bytes")
        require(final["final_literal_contract"]["theorems"] == request["contract"]["theorems"] == request["spec"]["contract_theorems"] == CONTRACT_NAMES, "Exactly the original five named contracts")
        require(["E128Expected46fb." + n for n in re.findall(r"^theorem\s+(\w+)", contract_raw.decode(), re.M)] == CONTRACT_NAMES, "Independent declaration-name extraction agrees with exact literal source")
        original_members = {row["path"]: row for row in final["original_zip_member_bindings"]}
        require(len(original_members) == len(final["original_zip_member_bindings"]) == 4417, "Complete original final-receipt member metadata retained")
        require(bound(original_members["proof/objects/E128Expected46fb.lean"]) == binding(contract_raw) and bound(original_members["proof/request.json"]) == binding(request_raw), "Original final archive member metadata binds actual literal and request bodies")
        require(all(bound(original_members["proof/objects/" + row["module"].replace(".", "/") + ".lean"]) == bound(row) for row in request["modules"]), "All1329 original proof-source member bindings match immutable request")
        require(all(bound(original_members["proof/inputs/" + row["path"]]) == bound(row) for row in request["data"]), "All7 original data-input member bindings match immutable request")
        proof = final["final_proof_authentication"]
        require(proof["source_commit"] == SOURCE and proof["source_tree"] == TREE and proof["strict_compile_kernel_pairs"] == 44 and proof["named_axiom_targets"] == 1314, "Actual final proof summary has original44 native pairs and1314 named reports")
        require(proof["commands"] == bound(original_members["proof/commands.json"]) and proof["verdict"] == final["final_verdict"] == bound(original_members["proof/verdict.json"]), "Original raw command/verdict bodies remain bound by exact archive-member metadata")
        require(len(request["modules"]) == 1329 and len(request["data"]) == 7 and len(plan["assembly"]["new_modules"]) + 1 == 44 and len(request["theorems"]) + len(request["borrowed_theorems"]) + len(CONTRACT_NAMES) == 1314, "Independent dimensions derived from immutable source request")
        strict_checks = [c["check"] for c in final["checks"] if c["stage"] == "unchanged strict original final proof validator"]
        require(strict_checks == ["Exact44compiler/kernel pairs and1314 named reports", "Exact1472 raw final proof command records", "Complete original final object digest inventory", "Original proof source identity", "Actual compiled original five-contract source", "Original source specification equals frozen request", "Original immutable contract data equals compiled guard"], "Actual unchanged proof validator records all7 required source/native/contract gates")
        require(final["counts"]["final_raw_proof_commands"] == 1472 and final["counts"]["final_object_metadata_entries"] == 1330 and final["counts"]["final_literal_contracts"] == 5, "Actual original final command/object/contract dimensions")
        require(len(final["allowed_axioms"]) == 3 and set(final["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}, "Exactly three permitted standard axioms")
        runtime = proof["runtime_identity"]
        require(runtime == final["environment_authentication"]["runtime_identity"], "Actual proof and bootstrap runtime identity agree")
        require(runtime["compiler_version"] == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)" and runtime["package_revisions"]["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474" and runtime["authenticated_release"] == {"archive_sha256": "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235", "verified_by_bootstrap": True}, "Original Lean/Mathlib and official release pins retained as original-run attestations")
        require(final["source_materialization_authentication"]["derived_commit"] == SOURCE and final["source_materialization_authentication"]["derived_tree"] == TREE and final["source_materialization_authentication"]["verified_source_members"] == 1371, "Original derived source materialization recorded without inventing a remote source ref")

        final_rows = {row["shard_id"]: row for row in final["shard_reports"]}
        require(len(final_rows) == len(final["shard_reports"]) == 24 and set(final_rows) == {f"s{i:02d}" for i in range(24)}, "Exact24 actual shard report cohort")
        union, leaf_ids, shards = {}, [], []
        native_pairs, named = 44, 1314
        for shard_plan in plan["shards"]:
            role = shard_plan["id"]
            report_raw = selected[f"readers/{role}/receipt-authentication.json"]
            shard = parse(report_raw)
            row = final_rows[role]
            require(binding(report_raw) == row["report"], "Actual final reader binds freshly produced shard report: " + role)
            require(shard["status"] == "SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED" and shard["shard_id"] == role and shard["leaf_ids"] == shard_plan["leaf_ids"] and shard["leaves"] == len(shard["leaf_ids"]) == 53, "Original exact leaf allocation and success: " + role)
            require(shard["identity"]["control_commit"] == ACTIVATION and shard["identity"]["run_id"] == "49250059132" and shard["identity"]["run_attempt"] == "1", "Original proof cohort identity: " + role)
            sp = shard["strict_proof_authentication"]
            require(sp["request"] == bound(shard_plan["request"]) and sp["source_commit"] == SOURCE and sp["source_tree"] == TREE and sp["runtime_identity"] == runtime, "Unchanged shard request/source/runtime: " + role)
            require(sp["strict_compile_kernel_pairs"] == row["strict_compile_kernel_pairs"] == 68 and sp["named_axiom_targets"] == row["named_axiom_targets"] == 404, "Exact original strict pairs/named reports: " + role)
            require(shard["bundle"] == row["bundle"] and shard["original_zip"] == row["original_zip"] and shard["artifact"]["id"] == row["artifact_id"], "Exact original shard receipt and embedded bundle bindings: " + role)
            require(set(sp["objects"]) == set(shard_plan["exports"]) and len(sp["objects"]) == 67, "All67 original exported object metadata rows retained: " + role)
            require(all(module not in union or union[module] == data for module, data in sp["objects"].items()), "Shared object metadata agrees across native shards: " + role)
            union.update(sp["objects"])
            leaf_ids.extend(shard["leaf_ids"])
            native_pairs += sp["strict_compile_kernel_pairs"]
            named += sp["named_axiom_targets"]
            shards.append({"role": role, "report": binding(report_raw), "leaves": 53, "pairs": 68, "named_reports": 404})
        require(sorted(leaf_ids) == list(range(1272)) and len(leaf_ids) == 1272, "Independent complete1272-leaf partition with no overlap or omission")
        imported = {row["module"]: bound(row) for row in final["imported_metadata_union"]}
        require(len(imported) == len(final["imported_metadata_union"]) == len(union) == 1286 and set(union) == set(plan["assembly"]["imported_modules"]) and union == imported, "Independently reconstructed1286-module metadata union equals actual final imported union")
        require(all(proof["objects"][module] == value for module, value in union.items()), "Actual final proof object metadata equals each original imported object identity")
        require(set(proof["objects"]) == set(union) | set(plan["assembly"]["new_modules"]) and len(proof["objects"]) == 1329, "Exact imported1286 plus43 new source-module object metadata")
        require(native_pairs == final["counts"]["strict_compile_kernel_pairs"] == 1676 and named == final["counts"]["named_axiom_reports"] == 11010, "Independent whole-run totals1676 pairs and11010 named reports")
        omitted = {row["path"]: row for row in final["original_omitted_object_index"]}
        expected_objects = {"objects/" + module.replace(".", "/") + ".olean": value["sha256"] for module, value in proof["objects"].items()}
        require(len(omitted) == len(final["original_omitted_object_index"]) == 1330 and set(omitted) == set(expected_objects) | {"objects/E128Expected46fb.olean"}, "Omitted original object inventory is1329 sources plusliteral guard")
        require(all(row["body_rehashed_by_this_reader"] is False for row in omitted.values()) and all(omitted[path]["sha256"] == sha for path, sha in expected_objects.items()), "Object metadata equality never becomes a new object-body rehash claim")

        artifacts = parse(selected["metadata/artifacts.json"])
        artifact_map = {row["id"]: row for row in artifacts["artifacts"]}
        inventories = final["original_download_metadata_inventories"]
        require(len(inventories) == 48 and {row["role"] for row in inventories} == {kind + f"-s{i:02d}" for i in range(24) for kind in ["receipt", "objects"]}, "Exact48 original receipt/object ZIP metadata roles")
        for row in inventories:
            artifact = artifact_map[row["artifact_id"]]
            require(row["original_zip_bytes"] == artifact["size_in_bytes"] and "sha256:" + row["original_zip_sha256"] == artifact["digest"] and artifact["workflow_run"]["id"] == 49250059132 and artifact["workflow_run"]["head_sha"] == ACTIVATION and row["new_object_body_rehash"] is False, "Original download inventory and actual artifact metadata agree without body inflation: " + row["role"])
        require(final["original_download_authentication_record"]["same_run_artifacts"] == 48 and final["original_download_authentication_record"]["all_extracted_files_rehashed"] is True, "Historical original importer body-authentication record retained as historical")
        for key in ["original_d2_donor_receipt_authenticated", "original_rows_1_4_receipt_authenticated", "original_same_run_object_body_authentication_record_reconciled", "original_48_zip_download_member_metadata_reconciled"]:
            require(final[key] is True, "Completed original receipt scope: " + key)
        for key in ["new_lean_or_kernel_execution", "archive_code_executed", "new_object_body_reauthentication", "new_object_header_validation", "new_full_runtime_archive_or_binary_body_rehash", "full_Erdos128_proved", "registered_H2_proved", "upstream_submission_or_merge"]:
            require(final[key] is False, "Unclaimed broader scope remains false: " + key)
        require(final["registered_stock_verdict"] is None and "46fb" in final["credit"] and "941d" in final["credit"] and "026b" in final["credit"], "No stock verdict; original proof/provenance authorship preserved")
        require((ACTUAL / "artifact.zip").read_bytes() == archive_raw and (ACTUAL / "outer-authentication.json").read_bytes() == outer_raw, "All actual input bytes unchanged after review")
        observations.update(archive=binding(archive_raw), outer_report=binding(outer_raw), actual_audit_run=outer["actual_run"],
                            source_packet_commit=outer["source_packet_commit"], final_report=binding(raw), original_run=final["original_run"],
                            original_source_commit=SOURCE, original_source_tree=TREE, original_plan=binding(plan_raw),
                            assembly_request=binding(request_raw), literal_source=binding(contract_raw),
                            literal_theorems=CONTRACT_NAMES, counts=final["counts"], original_runtime=runtime,
                            actual_shard_reports=shards, selected_zip_members=[{"path": p, **binding(v)} for p, v in selected.items()],
                            check_stage_counts=dict(Counter(c["stage"] for c in final["checks"])), credit=final["credit"])
        result.update(status="PASS_ACTUAL_ORIGINAL_D2_DONOR_ROWS_SOURCE_SCOPE_REVIEW", complete=True)
    except Exception as error:
        result["error"] = {"type": type(error).__name__, "message": str(error)}
    result.update(checks=checks, checked_count=len(checks), failed_checks=[c for c in checks if not c["passed"]], observations=observations,
                  semantic_contract_review={
                      "literal_core_mask": "Original donor domain2 selects exactly indices0..7 of Fin14 and all14 positions are occupied.",
                      "exact_donor": "For arbitrary nonnegative Fin14 weights of total1, original Boolean independent subsets have mass at most2/5; the original selected core has mass greater than1/2 and the occupied-support condition is retained. The conclusion supplies0<=t<=w of mass1/2 with original donor edge energy at most1/25.",
                      "exact_registered_donor": "The original SparseOn true (ImageRegion2) interface is proved from the same D2 donor.",
                      "exact_rows": "The original13-row lookup has donor domain2 exactly for rows1 or4.",
                      "exact_transfer": "For rows1/4 only, the original Fin8+Fin8 nonnegative normalized weights, strict independent-set bound<2/5, heavy-left-half hypothesis and original active-support condition produce I,j with feasible half-mass residual and25 times the original choose energy<=1. No extra seed/isolation premise is introduced."},
                  limits={"proof_or_receipt_reader_rerun": False, "original_receipt_zip_download": False, "original_receipt_zip_payload_rehash_by_this_review": False,
                          "new_lean_or_kernel_execution": False, "archived_code_execution": False, "new_object_body_reauthentication": False,
                          "new_runtime_binary_body_rehash": False, "original_raw1472command_bodies_directly_reread_here": False,
                          "original_command_acceptance_basis": "Exact actual hosted peer-reviewed inner reader report, source/command/verdict body pins and passed original-validator gates; the original33.9MB final receipt was not downloaded again.",
                          "whole_outer_transport_review": "Separate audit_prs review; this review independently binds selected semantic inputs and their actual ZIP CRCs.",
                          "registered_H2_proved": False, "full_Erdos128_proved": False, "stock_verdict": None, "upstream_submission_or_merge": False,
                          "claim_or_ref_mutation": False}, reproducer=binding(Path(__file__).read_bytes()))
    with OUTPUT.open("x") as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({"status": result["status"], "complete": result["complete"], "checked_count": len(checks), "report": binding(OUTPUT.read_bytes())}, sort_keys=True))
    return 0 if result["complete"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
