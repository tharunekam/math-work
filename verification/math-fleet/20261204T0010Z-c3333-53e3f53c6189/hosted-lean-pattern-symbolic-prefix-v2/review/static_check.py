#!/usr/bin/env python3
"""Offline L8 repair packet check. No Lean, network, author checkers or old controls."""
import argparse
import ast
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml

sys.dont_write_bytecode = True
NAMES = ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixLReview"]
SHORT = ["catalogRows_size", "transposeRows_size", "catalogIndex_bounded", "transposeRows_parity",
         "transposeRaw_parity", "transposeRaw_bounded", "transposeIndex_involutive", "transposeIndex_no_fixed"]
OLD_PREFIX = "06cb748fe4433cb9c0871dec3aec48736208343441117858a78ed6acdc6f11d7"
NEW_PREFIX = "90ecb931f9cd6480a7ef9ac4ff39755adb7b91ba2ad5171659929d87aa7bbe70"
OLD_FULL = "f5e1470a6a6d976711a4e4c6bdbc4b8e2339e014962d3b3e428cf01c216f4055"
NEW_FULL = "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
PREFIX_MANIFEST = "22a7576cdf55a3ce35ceaf3d9505f023f7c32481e81a2d9fda4fb85765817038"
FULL_MANIFEST = "d4847267b30d2fef4ab8bb242412ed5f96fbe01853d763109d583ba908a85836"
BASELINE_MANIFEST = "bf34ad5a4b7619bc0ff552f75a5bd4c32bd244134774aacf893e3eb361442964"
FAILURE = "f61d356725eac4fe5c8e13bb2c07d259911f44b23e31702e719c582220705643"
OLD_CALL = "getElem!_pos _ _ hi"
NEW_CALL = "getElem!_pos (Array.ofFn f) j.val hi"


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def read(p):
    return json.loads(Path(p).read_text())


def manifest_check(folder):
    value = read(folder / "MANIFEST.json")
    names = set()
    for row in value["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in names
        names.add(row["path"])
        f = folder / rel
        assert f.is_file() and not f.is_symlink()
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()} == names | {"MANIFEST.json"}
    return {"sha256": sha(folder / "MANIFEST.json"), "bound_files": len(names),
            "bound_bytes": sum(row["bytes"] for row in value["files"])}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    p = args.packet.resolve()
    w = p.parent
    old = w / "hosted-lean-pattern-symbolic-prefix-v1"
    source = w / "c3333-pattern-prefix-diagnostic-v6"
    candidate = w / "c3333-pattern-normalization-review-v7"
    checks = {}
    for f in p.rglob("*.py"):
        ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"):
        read(f)
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("l8_driver", p / "run_hosted.py")
    d = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(d)
    r = d.request(p)
    prior = read(old / "helper-request.json")
    assert d.MODULES == NAMES and d.ORIGINAL_MODULES == ["Geometry35"]
    assert (d.THEOREM_COUNT, d.DEPENDENCY_THEOREM_COUNT, d.NEW_THEOREM_COUNT) == (68, 60, 8)
    assert [len(m["declarations"]) for m in r["modules"]] == [23, 37, 8]
    assert r["packet_kind"] == "hosted_pattern_symbolic_prefix" and r["packet_revision"] == 2
    assert r["diagnostic_only"] is True and r["full_pattern_module_checked"] is False
    assert r["new_mathematical_credit"] == 0 and r["new_modules_kernel_checked"] is False
    assert r["hosted_job_started"] is False
    assert (r["full_pattern_reports_still_required"], r["full_bridge_reports_still_required"]) == (26, 191)
    assert r["pins"] == prior["pins"] == d.PINS
    assert d.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    for m in r["modules"]:
        assert (p / m["source"]).read_bytes() == (w / m["local_review_source"]).read_bytes()
    for m, before in zip(r["modules"][:2], prior["modules"][:2], strict=True):
        for key in ["name", "source", "bytes", "sha256", "declarations", "imports", "local_imports"]:
            assert m[key] == before[key]
        assert (p / m["source"]).read_bytes() == (old / before["source"]).read_bytes()
    assert r["modules"][0]["original_path"] == prior["modules"][0]["original_path"]
    assert all("original_path" not in m for m in r["modules"][1:])
    assert r["modules"][2]["declarations"] == ["Packing35.PatternPrefixLReview." + x for x in SHORT]
    assert prior["modules"][2]["declarations"] == ["Packing35.PatternPrefixKReview." + x for x in SHORT]
    assert (p / "review/A214294IndependentHelperAudit.lean").read_text() == d.audit_source(r)
    checks["three_modules_68_unique_names_two_fixed_dependencies_original_geometry_only"] = "PASS"
    checks["diagnostic_only_zero_added_credit_full26_and191_separate"] = "PASS"

    new_full_path = p / "reference/PatternNormalization35Review.v7.lean"
    old_full_path = p / "reference/PatternNormalization35Review.v6.lean"
    assert new_full_path.stat().st_size == 38944 and sha(new_full_path) == NEW_FULL
    assert old_full_path.stat().st_size == 38927 and sha(old_full_path) == OLD_FULL
    new_full, old_full = new_full_path.read_text(), old_full_path.read_text()
    assert old_full.count(OLD_CALL) == 1 and new_full == old_full.replace(OLD_CALL, NEW_CALL, 1)
    assert len(new_full.encode()) - len(old_full.encode()) == 17
    inventory = read(p / "reference/full-v7-theorem-inventory.json")["theorems"]
    assert len(inventory) == 26 and d.source_policy(new_full_path)["declared_theorems"] == d.source_policy(old_full_path)["declared_theorems"] == inventory
    assert re.findall(r"^(?:import|set_option|#check|#print) .*$", new_full, re.M) == re.findall(r"^(?:import|set_option|#check|#print) .*$", old_full, re.M)
    assert (p / "reference/full-v7-source.diff").read_text() == "".join(difflib.unified_diff(
        old_full.splitlines(True), new_full.splitlines(True), fromfile="PatternNormalization35Review.v6.lean", tofile="PatternNormalization35Review.v7.lean"))
    assert sha(p / "reference/full-v7-SOURCE_REVIEW.json") == "51ccf57192db8424a59104d7082ec8d44e796e918ea93e08f440c79761cb292a"
    checks["full_candidate_only_explicit_array_index_arguments_all26_and_other_bytes_retained"] = "PASS"
    construction_path = p / "reference/prefix-construction.json"
    assert sha(construction_path) == r["prefix_construction_sha256"] == "853e418e622aa809691daef1b874528c245db6511ba6d3f98b6bea35aa9b45b3"
    construction = read(construction_path)
    assert construction["kind"] == "exact_explicit_lookup_repair_diagnostic_prefix"
    assert construction["full_source"]["sha256"] == NEW_FULL and construction["full_source_manifest"]["sha256"] == FULL_MANIFEST
    assert len(construction["prefixes"]) == 1
    item = construction["prefixes"][0]
    assert item["module"] == "PatternPrefixLReview" and item["namespace"] == "Packing35.PatternPrefixLReview"
    assert item["theorems"] == r["modules"][2]["declarations"]
    assert item["imports"] == ["PhysicalSymmetry35Review"]
    assert item["cut_end_byte_exclusive"] == r["modules"][2]["prefix_cut_end_byte_exclusive"] == 24661
    prefix = new_full_path.read_bytes()[:24661]
    assert prefix.count(b"\n") == item["cut_through_line"] == 875
    assert prefix.endswith(b"#check transposeIndex_no_fixed\n")
    assert hashlib.sha256(prefix).hexdigest() == item["original_prefix_sha256"]
    preamble = construction["common_preamble_utf8"]
    assert preamble.startswith("/-\n") and hashlib.sha256(preamble.encode()).hexdigest() == construction["common_preamble_sha256"]
    rename = item["namespace_rename"]
    assert rename == {"from": "namespace Packing35.PatternNormalizationReview\n", "to": "namespace Packing35.PatternPrefixLReview\n", "occurrences": 1}
    assert prefix.count(rename["from"].encode()) == 1
    suffix = "\n" + "".join("#print axioms " + name + "\n" for name in SHORT) + "\nend Packing35.PatternPrefixLReview\n"
    assert suffix == item["appended_suffix_utf8"] and hashlib.sha256(suffix.encode()).hexdigest() == item["appended_suffix_sha256"]
    expected_prefix = preamble.encode() + prefix.replace(rename["from"].encode(), rename["to"].encode(), 1) + suffix.encode()
    lp = p / "derived/PatternPrefixLReview.lean"
    assert lp.read_bytes() == expected_prefix and lp.stat().st_size == 25357 and sha(lp) == NEW_PREFIX
    kp = p / "reference/PatternPrefixKReview.lean"
    assert kp.read_bytes() == (old / "derived/PatternPrefixKReview.lean").read_bytes() and sha(kp) == OLD_PREFIX
    assert lp.read_text() == kp.read_text().replace("uncompiled Pattern V6", "uncompiled Pattern V7", 1).replace("Packing35.PatternPrefixKReview", "Packing35.PatternPrefixLReview").replace(OLD_CALL, NEW_CALL, 1)
    code = d.lean_code(lp.read_text())
    assert re.findall(r"^#check (\S+)\s*$", code, re.M) == re.findall(r"^#print axioms (\S+)\s*$", code, re.M) == SHORT
    checks["exact_l8_cut_namespace_closure_and_k_to_l_only_approved_differences"] = "PASS"

    raw_path = p / "reference/failed-symbolic-prefix-v1-helper-receipt.json"
    assert raw_path.stat().st_size == 22322 and sha(raw_path) == FAILURE
    raw = read(raw_path)
    assert raw["packet_kind"] == "hosted_pattern_symbolic_prefix" and raw["packet_revision"] == 1
    assert raw["evidence_commit"] == "53c51c86e3cf6b346d09964cd205bb10044e0074"
    assert raw["request_sha256"] == sha(old / "helper-request.json") == "7c4bf0d567112ad7d7970dd06a22545ae732f5b2b12d03044efe19c87ab7ff98"
    assert raw["helper_check_passed"] is False and raw["kernel_compile_success"] is False and raw["pinned_inputs_verified"] is True
    assert raw["observed_axiom_report_count"] == 60 and raw["diagnostic_audit_scope"] == "successful_modules_only"
    assert raw["diagnostic_failed_modules"] == ["PatternPrefixKReview"] and raw["diagnostic_skipped_modules"] == []
    rows = {x["module"]: x for x in raw["compile_ledger"]["modules"]}
    failed = rows["PatternPrefixKReview"]
    assert failed == r["previous_diagnostic_failure"]["failed_module_row"]
    assert failed["source_sha256"] == OLD_PREFIX and failed["exit_code"] == 1 and failed["stopped_for"] is None
    assert failed["elapsed_seconds"] == 33.227800108 and failed["timeout_seconds"] == 180
    assert failed["json_parse_error_lines"] == [] and len(failed["compiler_errors"]) == 1
    error = failed["compiler_errors"][0]
    assert error["pos"] == {"column": 38, "line": 842} and error["endPos"] == {"column": 57, "line": 842}
    assert error["kind"] == "lean.synthInstanceFailed._namedError" and "GetElem? ℕ ℕ" in error["data"]
    assert all(int(line.split()[1]) == 0 for key in ["before", "after"] for line in failed["cgroup_memory_events_" + key].splitlines())
    for m in r["modules"][:2]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"] == m["sha256"]
        assert all(name in raw["axioms"] and set(raw["axioms"][name]) <= d.ALLOWED_AXIOMS for name in m["declarations"])
    assert set(raw["axioms"]) == {name for m in r["modules"][:2] for name in m["declarations"]}
    checks["actual_k_single_api_error_no_timeout_memory_events_60_allowed_dependency_reports"] = "PASS"
    integrity_path = p / "reference/failed-symbolic-prefix-v1-artifact-integrity.json"
    assert sha(integrity_path) == "cd4de52f03d4db099fdd726393c327b761b0866d5828f3b8e29e65d6bacff696"
    integrity = read(integrity_path)
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"] == FAILURE
    assert integrity["run_id"] == 47293756565 and integrity["commit"] == raw["evidence_commit"]
    assert integrity["zip_bytes"] == 690508 and integrity["zip_sha256"] == "9104de7de2c337d926b02f9abacb956fbcd19754b83f5da86806cea94a46faf4"
    assert integrity["failed_or_skipped_modules_have_no_olean"] is True
    checks["exact_complete_failed_k_artifact_integrity_reference_no_zip"] = "PASS"
    for key in ["previous_bridge_failure", "previous_parity_comparison"]:
        assert r[key] == prior[key]
    for filename in ["failed-full-v7-helper-receipt.json", "failed-full-v7-artifact-integrity.json", "parity-comparison-helper-receipt.json", "parity-comparison-artifact-integrity.json"]:
        assert (p / "reference" / filename).read_bytes() == (old / "reference" / filename).read_bytes()
    checks["prior_v7_and_j_observations_preserved_without_promoting_full_acceptance"] = "PASS"

    cfg = read(p / "review/runtime-config-delta.json")
    assignments = {"MODULE_HASHES": {m["name"]: m["sha256"] for m in r["modules"]},
                   "MODULE_IMPORTS": {m["name"]: m["imports"] for m in r["modules"]},
                   "MODULE_SECONDS": dict(zip(NAMES, [480, 300, 180])), "PACKET_REVISION": 2}
    assert cfg["top_level_assignments"] == assignments and cfg["baseline_packet"] == old.name
    original = (old / "run_hosted.py").read_text()
    expected = original
    for node in ast.parse(original).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id in assignments:
            name = node.targets[0].id
            fragment = ast.get_source_segment(original, node)
            assert expected.count(fragment) == 1
            expected = expected.replace(fragment, name + " = " + json.dumps(assignments[name], indent=4), 1)
    replacements = {"Expected the isolated Pattern symbolic lookup prefix v1 request": "Expected the isolated Pattern symbolic lookup prefix v2 request"}
    assert cfg["replacements"] == replacements
    for a, b in replacements.items():
        assert expected.count(a) == 1
        expected = expected.replace(a, b, 1)
    fragments = []
    for node in ast.walk(ast.parse(expected)):
        if isinstance(node, ast.Dict):
            for key, value in zip(node.keys, node.values):
                if isinstance(key, ast.Constant) and key.value == "limitations":
                    fragments.append(ast.get_source_segment(expected, value))
    assert len(fragments) == 1
    expected = expected.replace(fragments[0], json.dumps(cfg["receipt_limitations"], indent=4), 1)
    assert (p / "run_hosted.py").read_text() == expected
    assert (p / "run_hosted.sh").read_bytes() == (old / "run_hosted.sh").read_bytes()
    assert d.MODULE_SECONDS == r["resource_policy"]["module_seconds"] == dict(zip(NAMES, [480, 300, 180]))
    assert (d.COMPILE_SECONDS, d.AUDIT_SECONDS, d.RESERVE_BYTES) == (1500, 180, 512 * 1024 * 1024)
    checks["whole_driver_delta_inventory_revision_description_only_strict3_68_unchanged"] = "PASS"
    checks["same180_prefix_1320_source_180_audit_6g_and_source_options"] = "PASS"
    expected_workflow = (old / "replay.yml").read_text().replace(old.name, p.name).replace("PatternPrefixKReview.lean", "PatternPrefixLReview.lean")
    assert (p / "replay.yml").read_text() == expected_workflow
    workflow = yaml.load(expected_workflow, Loader=yaml.BaseLoader)
    remote = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/" + p.name
    paths = [".github/workflows/c3333-pattern-prefix.yml"] + [remote + "/" + name for name in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]]
    paths += [remote + "/" + m["source"] for m in r["modules"]] + [remote + "/reference/" + name for name in ["pinned-statement.lean", "lake-manifest.json"]]
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 9
    assert workflow["on"]["push"]["branches"] == ["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["concurrency"] == {"group": "c3333-pattern-prefix-53e3f53c6189", "cancel-in-progress": "false"}
    assert workflow["permissions"] == {"contents": "read"} and r["publication"]["remote_packet"] == remote
    checks["same_owned_workflow_group_finalizer_and_nine_exact_l_paths"] = "PASS"

    provenance = read(p / "source-provenance.json")
    for name, row in provenance["packet_inputs"].items():
        f = p / name
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in provenance["protected_workspace_files"]:
        f = w / row["path"]
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert manifest_check(old)["sha256"] == sha(p / "reference/runtime-symbolic-prefix-v1-MANIFEST.json") == BASELINE_MANIFEST
    assert manifest_check(candidate)["sha256"] == sha(p / "reference/full-v7-MANIFEST.json") == FULL_MANIFEST
    assert manifest_check(source)["sha256"] == sha(p / "reference/prefix-source-MANIFEST.json") == r["modules"][2]["local_review_manifest_sha256"] == PREFIX_MANIFEST
    assert sha(p / "reference/prefix-source-SOURCE_REVIEW.json") == "41ec6e79bee2080a6774581c6ce991954349aa015c8768d0e8d144d06037e6d3"
    assert (p / "reference/prefix-source-SOURCE_REVIEW.json").read_bytes() == (source / "SOURCE_REVIEW.json").read_bytes()
    for f in p.rglob("*"):
        if f.is_file():
            assert f.suffix != ".zip" and re.search(rb"Automation_[0-9a-f]{32}", f.read_bytes()) is None
    checks["frozen_source_manifests_reviews_provenance_and_protected_predecessor"] = "PASS"
    result = {"status": "L8_SYMBOLIC_PREFIX_STATIC_PASS_UNCOMPILED", "packet_kind": r["packet_kind"],
              "packet_revision": 2, "diagnostic_only": True, "module_count": 3, "theorem_count": 68,
              "dependency_theorem_count": 60, "new_theorem_count": 8, "new_mathematical_credit": 0,
              "full_pattern_module_checked": False, "full_bridge_reports_still_required": 191,
              "request_sha256": sha(p / "helper-request.json"), "driver_sha256": sha(p / "run_hosted.py"),
              "workflow_sha256": sha(p / "replay.yml"), "checks": checks,
              "manifest_checked": manifest_check(p) if args.check_manifest else None,
              "lean_executed": False, "kernel_checked": False, "controls_rerun": False,
              "source_author_checkers_rerun": False, "network_requests": 0, "git_writes": 0,
              "hosted_jobs_started": 0, "official_checked": False, "full_root_accepted": False, "publication_ready": False}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
