#!/usr/bin/env python3
"""Bind an immutable peer Root candidate without changing the reviewed gate driver."""
import argparse
import copy
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
REPO = HERE.parents[5]
PREFIX = "verification/e107-reduced-9538/session-8738/group256"
SOURCE_COMMIT = "b5012b2d734fa405d1414527f566b47cf9d79d0d"
ROOT_COMMIT = "ae6d33ac2615c421cf86405e6ba7f2945247c779"
PEER_REVIEW_COMMIT = "2f25f5b3e08fd3afc9798fc12ffa59cc8e285f7f"
ROOT = {"path": "lemmas/E107Session8f15/Root.lean", "bytes": 322143,
        "sha256": "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2",
        "git_blob": "6fb29295a576e9150d58b399930e0c6f0d6d208c"}
BASE_MANIFEST = "0961bf5ae404b996ca490169dda858998e38f4c65bc3a70a0c34e8432475f317"
BASE_BUILDER = "2485075013ccd3776f0a0e3fa509a61cbf0552298d3e15935f9e0d8f68bf008c"
BASE_DRIVER = "324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66"
SOURCE_MANIFEST = "9650ad89c9497a6382507a70c84401a4b5da7e294ba06175668dfbd1c64d4fb6"
ROOT_REVIEW = "f4174a7af246056c6967f0f0002b90b4946bc3e7241475056efd74cb1e48741c"
LINT_REVIEW = "daa40108b7f9678774b5292dfef119c6f2cd2694143a939ed0a66ca25d1bbde1"
EVIDENCE = {
    "initial-gate-review.json": (REPO / PREFIX / "gate-review/initial/review.json",
        "ca7301bb7f40e658cf8d7b36f87dfe9f9f26cc1313d344dc84798202d21dc119"),
    "peer-root-review.json": (REPO / PREFIX / "source-review/peer-root/review.json", ROOT_REVIEW),
    "peer-native-readback.json": (REPO.parent / "audit/e107-peer-root-8738/readback.json",
        "581ef625e89ec70e49b530fe601c0aa034e3bf75207d5c59226c159f6f29a130"),
    "peer-independent-review.json": (REPO.parent / "audit/e107-peer-root-8738/independent-review.json",
        "2efebd76b382d5e2feec22cc1f5d28ace5b6c8ada92d6035af06055053f2e8f7"),
    "upstream-current-comparison.json": (REPO.parent / "audit/group256-upstream-current-8738.json",
        "4b94e70f48c549fdedccb65aa1199e72c2d0632c8a270077b6bd1ca4760e7872"),
}


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def enc(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def put(name, raw):
    path = HERE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--upstream", type=Path, required=True)
    cli.add_argument("--enable-reviewed-request", action="store_true",
                     help="Coordinator-only final preparation after source/gate review; never activates a workflow.")
    args = cli.parse_args()
    manifest_raw = (BASE / "staging-manifest.json").read_bytes()
    assert fp(manifest_raw)["sha256"] == BASE_MANIFEST
    manifest = json.loads(manifest_raw)
    assert manifest["source_checkpoint"] == SOURCE_COMMIT
    assert len(manifest["files"]) == 14 and manifest["live_workflow_included"] is False
    for row in manifest["files"]:
        assert fp((REPO / row["path"]).read_bytes()) == pin(row), row["path"]
    builder_raw = (BASE / "build_group256_gate.py").read_bytes()
    assert fp(builder_raw)["sha256"] == BASE_BUILDER
    helper = {"__file__": str(BASE / "build_group256_gate.py"), "__name__": "frozen_group256_builder"}
    exec(compile(builder_raw, str(BASE / "build_group256_gate.py"), "exec"), helper)
    old_raw = (BASE / "request.json").read_bytes()
    old = json.loads(old_raw)
    assert old["enabled"] is False
    baseline = json.loads((BASE / "baseline/request.json").read_bytes())
    current, _ = helper["current_inputs"](args.upstream.resolve(), baseline)
    assert current == old["upstream"]
    source_manifest_raw = (REPO / PREFIX / "source-manifest.json").read_bytes()
    assert fp(source_manifest_raw)["sha256"] == SOURCE_MANIFEST
    source_manifest = json.loads(source_manifest_raw)
    assert helper["git"](REPO, "rev-parse", SOURCE_COMMIT + ":" + PREFIX + "/source-manifest.json") == fp(source_manifest_raw)["git_blob"]
    original_stages, original_validation, original_audits = helper["source_request"](baseline, source_manifest, SOURCE_COMMIT)
    assert original_stages == old["stages"] and original_validation == old["validation_sources"] and original_audits == old["audits"]
    evidence = {}
    for name, (path, sha256) in EVIDENCE.items():
        raw = path.read_bytes()
        assert fp(raw)["sha256"] == sha256, name
        evidence[name] = json.loads(raw)
        put(name, raw)
    reviewed = evidence["peer-root-review.json"]
    assert reviewed["status"] == "PEER_ROOT_STATIC_SOURCE_AND_CURRENT_LINT_REVIEW_PASS"
    assert reviewed["source"] == ROOT and reviewed["peer_source_checkpoint"] == ROOT_COMMIT
    assert reviewed["peer_owner"] == "sess-20261214-0409-8f15"
    assert reviewed["exact_reversible_unique_use_delta_expansions"] == 128
    assert reviewed["retained_join_definitions"] == 127
    assert reviewed["public_namespace_and_all_public_contract_bytes_unchanged"] is True
    assert reviewed["proof_data_rfl_witnesses_and_source_credit_bytes_preserved"] is True
    assert reviewed["local_definition_count"] == {"original": 410, "peer": 282, "current_limit": 300}
    assert reviewed["lean_executed"] is False and reviewed["kernel_acceptance_claimed"] is False
    assert reviewed["suitable_as_pinned_candidate_for_unchanged_first_stock_root_check"] is True
    assert reviewed["current_lint"]["upstream_pin"] == old["upstream"]["commit"]
    assert reviewed["current_lint"]["exit_code"] == 0 and reviewed["current_lint"]["verdict"]["errors"] == []
    assert reviewed["current_lint"]["stderr"]["bytes"] == 0
    readback = evidence["peer-native-readback.json"]
    assert readback["status"] == "PASS_COMPLETE_NATIVE_PEER_SOURCE_AND_REVIEW_READBACK"
    assert readback["source_commit"] == ROOT_COMMIT and readback["review_commit"] == PEER_REVIEW_COMMIT
    assert readback["peer_source_modified"] is False and readback["lean_accepted"] is False
    peer_review = evidence["peer-independent-review.json"]
    assert peer_review["decision"] == "APPROVED_FOR_EXACT_HOSTED_GATE"
    peer_review_path = "verification/e107-reduced-9538/session-8f15/group163/independent-review.json"
    assert helper["tree"](REPO, PEER_REVIEW_COMMIT, [peer_review_path]) == {
        peer_review_path: fp((HERE / "peer-independent-review.json").read_bytes())["git_blob"]}
    root_raw = (REPO / ROOT["path"]).read_bytes()
    assert fp(root_raw) == pin(ROOT)
    assert helper["tree"](REPO, ROOT_COMMIT, [ROOT["path"]]) == {ROOT["path"]: ROOT["git_blob"]}
    assert subprocess.check_output(["git", "-C", str(REPO), "show", ROOT_COMMIT + ":" + ROOT["path"]]) == root_raw
    freshness = evidence["upstream-current-comparison.json"]
    assert freshness["old_commit"] == old["upstream"]["commit"]
    assert freshness["new_commit"] == "b91f71606d8d9939e7af985a31ccbe36a5a54818"
    assert freshness["trusted_files_compared"] == 109 and freshness["changed_files"] == []
    assert freshness["all_bound_inputs_identical"] is True
    assert freshness["tools_tree_before"] == freshness["tools_tree_after"] == old["upstream"]["tools_tree"]
    request = copy.deepcopy(old)
    request["stages"][0].update(source_path=ROOT["path"], **pin(ROOT))
    request["enabled"] = args.enable_reviewed_request
    request["scope"] = old["scope"].replace(
        "unchanged root and [256,512) quadrant reductions",
        "peer-owned private-representation Root refactor with unchanged public contracts and unchanged [256,512) quadrant reduction")
    assert request["scope"] != old["scope"]
    historical_pending = request.pop("pending_root_prerequisite")
    root = request["stages"][0]
    assert reviewed["module"] == root["module"] and reviewed["imports"] == root["imports"]
    assert reviewed["main_theorem"] == root["expected"]["theorem"]
    assert reviewed["target"] == root["expected"]["target"] and reviewed["hypothesis_count"] == 4
    assert reviewed["literal_main_type"] == request["audits"][0]["examples"][0]["type"]
    lint_raw = (HERE / "current-lint/review.json").read_bytes()
    assert fp(lint_raw)["sha256"] == LINT_REVIEW
    lint = json.loads(lint_raw)
    assert lint["status"] == "CURRENT_STATIC_LINT_PASS" and lint["upstream_pin"] == current["commit"]
    assert lint["peer_root_checkpoint"] == ROOT_COMMIT and lint["peer_root_source"] == ROOT
    assert lint["Lean_executed"] is False and lint["kernel_acceptance_claimed"] is False
    assert lint["all_input_and_candidate_hashes_unchanged"] is True and lint["temporary_overlay_removed"] is True
    assert lint["script"] == fp((HERE / "current_lint_preflight.py").read_bytes())
    assert [r["id"] for r in lint["stages"]] == [r["id"] for r in request["stages"]]
    all_inputs = {r["path"]: r for r in current["trusted_files"] + request["canonical"]}
    for row in lint["inputs"]:
        assert row == all_inputs[row["path"]]
    for actual, stage in zip(lint["stages"], request["stages"]):
        assert actual["source"] == pin(stage) and actual["source_path"] == stage["source_path"]
        assert actual["path"] == stage["path"] and actual["hypothesis_count"] == stage["hypothesis_count"]
        assert actual["exit_code"] == 0 and actual["verdict"]["ok"] is True
        assert actual["verdict"]["errors"] == [] and actual["stderr"]["bytes"] == 0
        for suffix in ("stdout", "stderr"):
            assert fp((HERE / "current-lint" / (stage["id"] + "." + suffix)).read_bytes()) == actual[suffix]
        for key in ("type", "problem", "theorem", "imports", "target"):
            assert actual["verdict"][key] == stage["expected"][key]
    root_binding = {
        "status": "PINNED_PEER_CANDIDATE_STATICALLY_REVIEWED_STOCK_VALIDATION_PENDING",
        "peer_owner": reviewed["peer_owner"], "peer_source_checkpoint": ROOT_COMMIT, "source": ROOT,
        "peer_independent_review_checkpoint": PEER_REVIEW_COMMIT,
        "independent_source_review": {"path": PREFIX + "/source-review/peer-root/review.json", **fp((HERE / "peer-root-review.json").read_bytes())},
        "all_seven_current_lint_receipt": {"path": PREFIX + "/gate/rebound/current-lint/review.json", **fp(lint_raw)},
        "historical_source_manifest_preserved": {"checkpoint": SOURCE_COMMIT, "path": PREFIX + "/source-manifest.json", **fp(source_manifest_raw)},
        "original_root": {"path": old["stages"][0]["source_path"], **pin(old["stages"][0])},
        "source_contract_only_change": "128 private Segment.leaf values are expanded at their sole use; all public contracts and other source bytes remain unchanged.",
        "root_module": root["module"], "root_imports": root["imports"],
        "root_literal_type": reviewed["literal_main_type"], "hypothesis_count": 4,
        "first_required_execution": "Unmodified current tools/check.sh on stage root; rejection aborts before quadrant, intermediate, or Group256 leaves.",
        "prior_Lean_or_kernel_acceptance_inferred": False, "root_premises_discharged": False,
        "ten_Group256_sources_or_quadrant_edited": False, "peer_source_edited": False,
        "claim_transfer_or_duplicate_root_repair": False,
    }
    request["root_prerequisite"] = root_binding
    request["provenance"]["group256"]["root_source_overlay"] = root_binding
    request["provenance"]["group256"]["historical_root_gate"] = {
        "request": {"path": PREFIX + "/gate/request.json", **fp(old_raw)},
        "staging_manifest": {"path": PREFIX + "/gate/staging-manifest.json", **fp(manifest_raw)},
        "historical_blocker": historical_pending,
    }
    request["provenance"]["group256"]["current_upstream_input_identity"] = {
        "path": PREFIX + "/gate/rebound/upstream-current-comparison.json",
        **fp((HERE / "upstream-current-comparison.json").read_bytes()),
        "observed_upstream_commit": freshness["new_commit"],
        "stable_execution_pin": current["commit"], "all_109_bound_inputs_identical": True,
    }
    # Reversing the explicitly enumerated root/provenance/enable overlay restores the reviewed request.
    restored = copy.deepcopy(request)
    restored["stages"][0] = old["stages"][0]
    restored["scope"] = old["scope"]
    restored["enabled"] = old["enabled"]
    restored["pending_root_prerequisite"] = historical_pending
    del restored["root_prerequisite"]
    for key in ("root_source_overlay", "historical_root_gate", "current_upstream_input_identity"):
        del restored["provenance"]["group256"][key]
    assert restored == old
    assert request["stages"][1:] == old["stages"][1:]
    assert request["audits"] == old["audits"] and request["validation_sources"] == old["validation_sources"]
    driver = (BASE / "check.py").read_bytes()
    assert fp(driver)["sha256"] == BASE_DRIVER
    workflow_name = "e107-packet-group256-8738.yml"
    workflow_raw = (BASE / workflow_name).read_bytes()
    workflow = workflow_raw.decode()
    substitutions = [
        ("active driver directory", "      DRIVER: " + PREFIX + "/gate\n", "      DRIVER: " + PREFIX + "/gate/rebound\n"),
        ("driver trigger path", "      - '" + PREFIX + "/gate/check.py'", "      - '" + PREFIX + "/gate/rebound/check.py'"),
        ("request trigger path", "      - '" + PREFIX + "/gate/request.json'", "      - '" + PREFIX + "/gate/rebound/request.json'"),
        ("peer Root trigger and checkout path", old["stages"][0]["source_path"], ROOT["path"]),
    ]
    changes = []
    for label, before, after in substitutions:
        count = workflow.count(before)
        assert count > 0 and after not in workflow, label
        changes.append({"label": label, "old": before, "new": after, "occurrences": count})
        workflow = workflow.replace(before, after)
    inverse = workflow
    for change in reversed(changes):
        assert inverse.count(change["new"]) == change["occurrences"]
        inverse = inverse.replace(change["new"], change["old"])
    assert inverse.encode() == workflow_raw
    assert not (REPO / request["workflow_path"]).exists(), "Do not overwrite or regenerate a live workflow"
    tests = helper["closure_tests"](driver, request)
    contracts = helper["source_contracts"](request["stages"], request["validation_sources"])
    request_raw = enc(request)
    tests.update(driver_sha256=fp(driver)["sha256"], request_sha256=fp(request_raw)["sha256"])
    put("check.py", driver); put("request.json", request_raw); put(workflow_name, workflow.encode())
    put("root-binding.json", enc(root_binding))
    put("source-contract-review.json", enc(contracts)); put("import-closure-tests.json", enc(tests))
    report = {
        "status": "PEER_ROOT_REBOUND_GATE_PREPARED_FOR_REVIEW",
        "session": old["session"], "source_checkpoint": SOURCE_COMMIT, "peer_root_checkpoint": ROOT_COMMIT,
        "original_staging_manifest": {"path": PREFIX + "/gate/staging-manifest.json", **fp(manifest_raw)},
        "initial_independent_review": fp((HERE / "initial-gate-review.json").read_bytes()),
        "peer_root_independent_review": fp((HERE / "peer-root-review.json").read_bytes()),
        "current_lint_review": fp(lint_raw), "driver": fp(driver), "driver_byte_identical": True,
        "request": fp(request_raw), "request_enabled": request["enabled"],
        "request_inverse_restores_reviewed_initial_data": True,
        "unchanged_original_stage_ids": [r["id"] for r in request["stages"][1:]],
        "all_validation_sources_and_literal_audits_unchanged": True,
        "workflow": fp(workflow.encode()), "workflow_changes": changes,
        "workflow_inverse_restores_reviewed_initial_bytes": True,
        "all_actions_resources_permissions_timeouts_and_always_upload_unchanged": True,
        "all_runtime_canonical_upstream_and_execution_blocks_unchanged": True,
        "inventories": helper["INVENTORIES"], "bounded_ancestry_tests": len(tests["tests"]),
        "source_contracts": contracts["source_count"], "new_Lean_or_kernel_execution": False,
        "new_CI_execution": False, "workflow_activated": False, "root_problem_proved": False,
        "all_990_proved": False, "Group256_acceptance_claimed": False,
        "next": "Independently review exact rebound bytes, prepare the enabled request after review, and let the sole shared-branch steward publish one activation. Actual stock/native acceptance still requires the immutable run artifact.",
    }
    put("rebind-review.json", enc(report))
    patches = []
    for name, before, after in (("request.json", old_raw, request_raw), (workflow_name, workflow_raw, workflow.encode())):
        patches.extend(difflib.unified_diff(before.decode().splitlines(True), after.decode().splitlines(True),
                       fromfile="initial/" + name, tofile="rebound/" + name))
    put("rebind.patch", "".join(patches).encode())
    paths = sorted(p for p in HERE.rglob("*") if p.is_file() and p.name != "staging-manifest.json")
    assert not any("lint-overlay-" in p.as_posix() or "__pycache__" in p.parts for p in paths)
    staging = {"session": old["session"], "claim_commit": old["claim_commit"],
               "source_checkpoint": SOURCE_COMMIT, "peer_root_checkpoint": ROOT_COMMIT,
               "status": "INACTIVE_PEER_ROOT_BOUND_GROUP256_GATE", "request_enabled": request["enabled"],
               "files": [{"path": p.relative_to(REPO).as_posix(), **fp(p.read_bytes())} for p in paths],
               "immutable_initial_manifest": {"path": PREFIX + "/gate/staging-manifest.json", **fp(manifest_raw)},
               "bound_stock_sources": request["stages"], "bound_validation_sources": request["validation_sources"],
               "live_workflow_included": False, "activation_owner": "coordinator and shared-branch Git steward"}
    put("staging-manifest.json", enc(staging))
    print(json.dumps({"driver": fp(driver), "request": fp(request_raw), "workflow": fp(workflow.encode()),
                      "rebind_review": fp(enc(report)), "staging_manifest": fp(enc(staging)),
                      "files": len(paths), "enabled": request["enabled"], "Lean_or_kernel_execution": False}, indent=2))


if __name__ == "__main__":
    main()
