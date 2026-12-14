#!/usr/bin/env python3
"""Review the exact peer-root overlay and prospective Boolean-only activation."""
from pathlib import Path
import copy
import datetime
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
BASE = GROUP / "gate"
REBOUND = BASE / "rebound"
OMA = REPO.parent / "oma"
ROOT_PATH = "lemmas/E107Session8f15/Root.lean"
OLD_ROOT_PATH = "lemmas/E107Session82f0/Prototype/Root.lean"
PREFIX = "verification/e107-reduced-9538/session-8738/group256"
PINS = {
    "check.py": "324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66",
    "request.json": "92e9b9136a7e33d221e154d5915d8cecfc3b6734578c033ebc14bce2117ae7d6",
    "e107-packet-group256-8738.yml": "825f7335a66805fffbf09728a8a4e21dbbdec113ed2d5fc3ad2e5765c8adef42",
    "staging-manifest.json": "9173e2eac5f175654b9ab0ee4a00cbff6c130b66b08ecaf11c1a08b84f4fed80"}


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def check(raw, record):
    assert identity(raw) == {k: record[k] for k in ("bytes", "sha256", "git_blob")}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def enc(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def main():
    pins = {}
    for name, expected in PINS.items():
        raw = (REBOUND / name).read_bytes()
        assert identity(raw)["sha256"] == expected
        pins[name] = identity(raw)
    manifest_raw = (REBOUND / "staging-manifest.json").read_bytes()
    manifest = json.loads(manifest_raw)
    assert len(manifest["files"]) == 31
    for row in manifest["files"]:
        check((REPO / row["path"]).read_bytes(), row)
    assert manifest["request_enabled"] is manifest["live_workflow_included"] is False
    assert (REBOUND / "check.py").read_bytes() == (BASE / "check.py").read_bytes()
    original_raw = (BASE / "request.json").read_bytes()
    assert identity(original_raw)["sha256"] == "2a71852df24b3664fff4ded30761496578770e46a4ec32bdedd23e90fe1dc874"
    original = json.loads(original_raw)
    request_raw = (REBOUND / "request.json").read_bytes()
    request = json.loads(request_raw)
    assert request["enabled"] is False and enc(request) == request_raw
    restored = copy.deepcopy(request)
    restored["scope"] = original["scope"]
    restored["stages"][0] = original["stages"][0]
    restored.pop("root_prerequisite")
    restored["pending_root_prerequisite"] = original["pending_root_prerequisite"]
    for name in ("root_source_overlay", "historical_root_gate", "current_upstream_input_identity"):
        restored["provenance"]["group256"].pop(name)
    assert restored == original
    assert request["scope"] == original["scope"].replace(
        "unchanged root and [256,512) quadrant reductions",
        "peer-owned private-representation Root refactor with unchanged public contracts and unchanged [256,512) quadrant reduction")
    root = request["stages"][0]
    old_root = original["stages"][0]
    peer = {"path": ROOT_PATH, "bytes": 322143,
            "sha256": "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2",
            "git_blob": "6fb29295a576e9150d58b399930e0c6f0d6d208c"}
    assert root == {**old_root, "source_path": ROOT_PATH, **{k: peer[k] for k in ("bytes", "sha256", "git_blob")}}
    check((REPO / ROOT_PATH).read_bytes(), peer)
    assert (REPO / ROOT_PATH).read_bytes() == git(REPO, "show", "ae6d33ac2615c421cf86405e6ba7f2945247c779:" + ROOT_PATH)
    assert request["stages"][1:] == original["stages"][1:]
    for key in ("validation_sources", "audits", "runtime", "canonical", "upstream", "execution",
                "proof_source_cap_bytes", "native_seed_stock_stage", "workflow_path", "session", "claim_commit"):
        assert request[key] == original[key], key
    assert manifest["bound_stock_sources"] == request["stages"]
    assert manifest["bound_validation_sources"] == request["validation_sources"]

    prerequisite = request["root_prerequisite"]
    assert prerequisite == request["provenance"]["group256"]["root_source_overlay"]
    assert prerequisite["status"] == "PINNED_PEER_CANDIDATE_STATICALLY_REVIEWED_STOCK_VALIDATION_PENDING"
    assert prerequisite["peer_owner"] == "sess-20261214-0409-8f15"
    assert prerequisite["peer_source_checkpoint"] == "ae6d33ac2615c421cf86405e6ba7f2945247c779"
    assert prerequisite["source"] == peer
    for key in ("prior_Lean_or_kernel_acceptance_inferred", "root_premises_discharged",
                "ten_Group256_sources_or_quadrant_edited", "peer_source_edited", "claim_transfer_or_duplicate_root_repair"):
        assert prerequisite[key] is False
    review_raw = (GROUP / "source-review/peer-root/review.json").read_bytes()
    assert identity(review_raw)["sha256"] == "f4174a7af246056c6967f0f0002b90b4946bc3e7241475056efd74cb1e48741c"
    check(review_raw, prerequisite["independent_source_review"])
    assert review_raw == (REBOUND / "peer-root-review.json").read_bytes()
    review = json.loads(review_raw)
    assert prerequisite["root_literal_type"] == review["literal_main_type"] == request["audits"][0]["examples"][0]["type"]
    assert prerequisite["root_module"] == root["module"] and prerequisite["root_imports"] == root["imports"]
    assert prerequisite["hypothesis_count"] == root["hypothesis_count"] == 4
    source_manifest_path = GROUP / "source-manifest.json"
    check(source_manifest_path.read_bytes(), prerequisite["historical_source_manifest_preserved"])
    assert identity(source_manifest_path.read_bytes())["sha256"] == "9650ad89c9497a6382507a70c84401a4b5da7e294ba06175668dfbd1c64d4fb6"
    for row in request["stages"][1:] + request["validation_sources"]:
        check((REPO / row["source_path"]).read_bytes(), row)
        assert (REPO / row["source_path"]).read_bytes() == git(REPO, "show", "b5012b2d734fa405d1414527f566b47cf9d79d0d:" + row["source_path"])

    lint_raw = (REBOUND / "current-lint/review.json").read_bytes()
    check(lint_raw, prerequisite["all_seven_current_lint_receipt"])
    assert identity(lint_raw)["sha256"] == "daa40108b7f9678774b5292dfef119c6f2cd2694143a939ed0a66ca25d1bbde1"
    lint = json.loads(lint_raw)
    assert lint["status"] == "CURRENT_STATIC_LINT_PASS" and len(lint["stages"]) == 7
    earlier_lint = json.loads((GROUP / "source-review/current-lint/review.json").read_bytes())
    identity_keys = ("path", "bytes", "sha256", "git_blob")
    assert [{k: row[k] for k in identity_keys} for row in lint["inputs"]] == earlier_lint["inputs"]
    canonical_by_path = {row["path"]: row for row in request["canonical"]}
    for row in lint["inputs"]:
        if "module" in row:
            assert row["module"] == canonical_by_path[row["path"]]["module"]
    for row, stage in zip(lint["stages"], request["stages"]):
        assert row["id"] == stage["id"] and row["path"] == stage["path"]
        assert row["source"] == {k: stage[k] for k in ("bytes", "sha256", "git_blob")}
        assert row["argv"][1:] == ["-I", "tools/lint.py", stage["path"], "data/catalog.json"]
        stdout = (REBOUND / "current-lint" / (row["id"] + ".stdout")).read_bytes()
        stderr = (REBOUND / "current-lint" / (row["id"] + ".stderr")).read_bytes()
        check(stdout, row["stdout"])
        check(stderr, row["stderr"])
        assert row["exit_code"] == 0 and stderr == b""
        assert json.loads(stdout) == row["verdict"] and row["verdict"]["ok"] is True and row["verdict"]["errors"] == []
        previous_stdout = (GROUP / "source-review/peer-root/lint.stdout") if row["id"] == "root" else (
            GROUP / "source-review/current-lint" / (row["id"] + ".stdout"))
        assert stdout == previous_stdout.read_bytes()
        for key, value in stage["expected"].items():
            if key not in ("verdict", "reason"):
                assert row["verdict"][key] == value

    comparison_raw = (REBOUND / "upstream-current-comparison.json").read_bytes()
    comparison = json.loads(comparison_raw)
    assert comparison["old_commit"] == request["upstream"]["commit"]
    assert comparison["new_commit"] == "b91f71606d8d9939e7af985a31ccbe36a5a54818"
    assert comparison["all_bound_inputs_identical"] is True and comparison["changed_files"] == []
    assert comparison["trusted_files_compared"] == 109
    bound_inputs = request["upstream"]["trusted_files"] + request["canonical"]
    assert len(bound_inputs) == 109
    for row in bound_inputs:
        assert git(OMA, "rev-parse", comparison["new_commit"] + ":" + row["path"]).decode().strip() == row["git_blob"]
    assert git(OMA, "rev-parse", comparison["new_commit"] + ":tools").decode().strip() == request["upstream"]["tools_tree"]

    workflow_name = "e107-packet-group256-8738.yml"
    old_workflow = (BASE / workflow_name).read_text()
    new_workflow = (REBOUND / workflow_name).read_text()
    changes = [("      DRIVER: " + PREFIX + "/gate\n", "      DRIVER: " + PREFIX + "/gate/rebound\n", 1),
               ("      - '" + PREFIX + "/gate/check.py'", "      - '" + PREFIX + "/gate/rebound/check.py'", 1),
               ("      - '" + PREFIX + "/gate/request.json'", "      - '" + PREFIX + "/gate/rebound/request.json'", 1),
               (OLD_ROOT_PATH, ROOT_PATH, 2)]
    expected_workflow = old_workflow
    for old, new, count in changes:
        assert expected_workflow.count(old) == count
        expected_workflow = expected_workflow.replace(old, new)
    assert expected_workflow == new_workflow
    assert not (REPO / request["workflow_path"]).exists()

    enabled = copy.deepcopy(request)
    enabled["enabled"] = True
    enabled_raw = enc(enabled)
    assert request_raw.count(b'"enabled": false') == 1
    assert enabled_raw == request_raw.replace(b'"enabled": false', b'"enabled": true', 1)
    expected_enabled = {"bytes": 75551, "sha256": "69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58",
                        "git_blob": "dd9f339d12b183f287213706bf4adfd403860576"}
    assert identity(enabled_raw) == expected_enabled
    # Preserve the reviewed disabled controls as evidence, not as live inputs.
    (HERE / "reviewed-disabled-request.json").write_bytes(request_raw)
    reader_review_raw = (GROUP / "gate-review/unbound-reader/review.json").read_bytes()
    assert identity(reader_review_raw)["sha256"] == "7f93ab3974efd6c5a3949e14167a3790fc5b54f1f00495da015c92db58172de1"
    assert identity((GROUP / "reader/audit_artifact.py").read_bytes())["sha256"] == "eaea77f6a6f1041babf1ae4832cdd2546f250c25e281e11b6566aac709f5dff0"

    report = {
        "status": "REBOUND_GATE_STATIC_REVIEW_PASS_READY_FOR_EXACT_ACTIVATION_PREPARATION",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "review_script": identity(Path(__file__).read_bytes()), "frozen_disabled_gate": pins,
        "manifest_files_authenticated": 31,
        "driver_byte_identical_to_independently_reviewed_initial_gate": True,
        "request_inverse_restores_reviewed_initial_data": True,
        "request_only_effective_source_change": {"old": OLD_ROOT_PATH, "new": peer,
                                                "unchanged_public_type_and_original_stage_behavior": True},
        "all_six_other_stock_stages_five_validation_sources_and_five_literal_audits_unchanged": True,
        "all_runtime_toolchain_inputs_execution_limits_and_acceptance_predicates_unchanged": True,
        "historical_manifest_and_all_ten_group256_sources_preserved": True,
        "peer_root_review": identity(review_raw), "all_seven_current_lint_receipt": identity(lint_raw),
        "all_seven_lint_raw_verdicts_identical_to_independent_prior_executions": True,
        "current_upstream_comparison": {**comparison, "independently_checked_git_object_ids": 109},
        "workflow_changes_only_driver_routes_and_peer_root_source_routes": True,
        "permissions_actions_and_resource_settings_unchanged": True,
        "inventories": {"stock_checks": 7, "strict_compiler_fresh_kernel_pairs": 17,
                        "literal_type_examples": 21, "named_axiom_reports": 37,
                        "positioned_audit_messages": 74, "wrapped_commands": 41, "trusted_inputs": 109},
        "unbound_reader_review": identity(reader_review_raw),
        "prospective_enabled_request": expected_enabled,
        "only_allowed_activation_preparation_mutation": "Change the sole request.enabled Boolean from false to true; preserve all source, driver, workflow and contract bytes, and refresh evidence hashes accordingly.",
        "static_ready_for_steward_activation_after_exact_checkpoint_and_readback": True,
        "actual_enabled_request_written_by_reviewer": False, "live_workflow_written_by_reviewer": False,
        "peer_source_edited": False, "claim_transferred": False,
        "Lean_or_kernel_executed": False, "CI_executed": False,
        "Group256_acceptance_claimed": False, "root_problem_proved": False,
        "all_990_proved": False, "publication_performed": False,
        "post_activation_requirement": "The unchanged first stock-root stage must accept the peer source, then all seven stock stages and seventeen compiler/kernel pairs must pass. Bind the separately reviewed reader to the real activation/run/job/artifact and authenticate its original ZIP before any PROVED claim."}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(destination.relative_to(REPO)),
                      "identity": identity(destination.read_bytes()), "prospective_enabled_request": expected_enabled}, indent=2))


if __name__ == "__main__":
    main()
