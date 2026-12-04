#!/usr/bin/env python3
"""Offline K8 packet consistency check. Never executes Lean or historical controls."""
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
NAMES = ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixKReview"]
SHORT = ["catalogRows_size", "transposeRows_size", "catalogIndex_bounded",
         "transposeRows_parity", "transposeRaw_parity", "transposeRaw_bounded",
         "transposeIndex_involutive", "transposeIndex_no_fixed"]
K_SHA = "06cb748fe4433cb9c0871dec3aec48736208343441117858a78ed6acdc6f11d7"
FULL_SHA = "f5e1470a6a6d976711a4e4c6bdbc4b8e2339e014962d3b3e428cf01c216f4055"
OLD_FULL_SHA = "8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8"
FAILURE_SHA = "47f4d4cd560abe5093336643efcc11e2ca117d435776e2f3f70a649cdc24d58c"
PARITY_SHA = "4449a68568b0113068d2d3ea78e735b597d8251045335ca3c99443644d9d2a76"
PREFIX_MANIFEST = "d4b60193420614ca135c4295cb3bf4168b1af0e7d2967450cf91b4f1cc0007d8"
FULL_MANIFEST = "aa25c82353e290a6ebbddf327f35d39c6ebedcb9fef9b4d6d34c560b5279eee2"
BASELINE_MANIFEST = "b634dc1bfdaea66f58e23a97a219ac5909440a0f2ad2dcab094d54fa2edd768b"
REMOTE = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-pattern-symbolic-prefix-v1"
WORKFLOW = ".github/workflows/c3333-pattern-prefix.yml"


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def read(p):
    return json.loads(Path(p).read_text())


def manifest_check(p):
    manifest = read(p / "MANIFEST.json")
    names = set()
    for row in manifest["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in names
        names.add(row["path"])
        f = p / rel
        assert f.is_file() and not f.is_symlink()
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert {str(f.relative_to(p)) for f in p.rglob("*") if f.is_file()} == names | {"MANIFEST.json"}
    return {"sha256": sha(p / "MANIFEST.json"), "bound_files": len(names),
            "bound_bytes": sum(row["bytes"] for row in manifest["files"])}


def counters(text):
    return {line.split()[0]: int(line.split()[1]) for line in text.splitlines()}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    p = args.packet.resolve()
    w = p.parent
    old = w / "hosted-lean-pattern-parity-v1"
    source = w / "c3333-pattern-prefix-diagnostic-v5"
    full_source = w / "c3333-pattern-normalization-review-v6"
    checks = {}
    for f in p.rglob("*.py"):
        ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"):
        read(f)
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"

    spec = importlib.util.spec_from_file_location("symbolic_prefix_driver", p / "run_hosted.py")
    d = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(d)
    r = d.request(p)
    before = read(old / "helper-request.json")
    assert d.MODULES == NAMES and d.ORIGINAL_MODULES == ["Geometry35"]
    assert (d.THEOREM_COUNT, d.DEPENDENCY_THEOREM_COUNT, d.NEW_THEOREM_COUNT) == (68, 60, 8)
    assert [len(m["declarations"]) for m in r["modules"]] == [23, 37, 8]
    assert r["packet_kind"] == "hosted_pattern_symbolic_prefix" and r["packet_revision"] == 1
    assert r["diagnostic_only"] is True and r["full_pattern_module_checked"] is False
    assert r["new_modules_kernel_checked"] is False and r["hosted_job_started"] is False
    assert r["new_mathematical_credit"] == 0
    assert (r["full_pattern_reports_still_required"], r["full_bridge_reports_still_required"]) == (26, 191)
    assert r["pins"] == before["pins"] == d.PINS
    assert d.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    for m in r["modules"]:
        assert (p / m["source"]).read_bytes() == (w / m["local_review_source"]).read_bytes()
    for m, prior in zip(r["modules"][:2], before["modules"][:2], strict=True):
        for key in ["name", "source", "bytes", "sha256", "declarations", "imports", "local_imports"]:
            assert m[key] == prior[key]
        assert (p / m["source"]).read_bytes() == (old / prior["source"]).read_bytes()
    assert r["modules"][0]["original_path"] == before["modules"][0]["original_path"]
    assert all("original_path" not in m for m in r["modules"][1:])
    checks["exact_three_module_68_report_closure_original_geometry_only"] = "PASS"
    checks["accepted_dependency_source_bytes_pins_and_diagnostic_scope"] = "PASS"

    construction_path = p / "reference/prefix-construction.json"
    assert sha(construction_path) == r["prefix_construction_sha256"] == "f6556897ae5f7a6c3dcd79560244d29398fc0897b4f8e98e9b78ecc2aca16095"
    con = read(construction_path)
    assert con["kind"] == "exact_symbolic_lookup_diagnostic_prefix" and len(con["prefixes"]) == 1
    row = con["prefixes"][0]
    module = r["modules"][2]
    assert row["module"] == module["name"] == "PatternPrefixKReview"
    assert row["namespace"] == "Packing35.PatternPrefixKReview"
    assert row["theorems"] == module["declarations"] == [row["namespace"] + "." + x for x in SHORT]
    assert row["imports"] == module["imports"] == ["PhysicalSymmetry35Review"]
    full_path = p / con["full_source"]["path"]
    full = full_path.read_bytes()
    assert len(full) == con["full_source"]["bytes"] == 38927
    assert sha(full_path) == con["full_source"]["sha256"] == module["full_source_sha256"] == FULL_SHA
    assert sha(p / con["full_source_manifest"]["path"]) == FULL_MANIFEST
    assert row["cut_end_byte_exclusive"] == module["prefix_cut_end_byte_exclusive"] == 24644
    prefix = full[:24644]
    assert prefix.count(b"\n") == row["cut_through_line"] == module["prefix_cut_through_line"] == 875
    assert prefix.endswith(b"#check transposeIndex_no_fixed\n")
    assert hashlib.sha256(prefix).hexdigest() == row["original_prefix_sha256"]
    preamble = con["common_preamble_utf8"]
    assert preamble.startswith("/-\n") and hashlib.sha256(preamble.encode()).hexdigest() == con["common_preamble_sha256"]
    rename = row["namespace_rename"]
    assert rename == {"from": "namespace Packing35.PatternNormalizationReview\n",
                      "to": "namespace Packing35.PatternPrefixKReview\n", "occurrences": 1}
    assert prefix.count(rename["from"].encode()) == 1
    suffix = "\n" + "".join("#print axioms " + x + "\n" for x in SHORT) + "\nend Packing35.PatternPrefixKReview\n"
    assert suffix == row["appended_suffix_utf8"]
    assert hashlib.sha256(suffix.encode()).hexdigest() == row["appended_suffix_sha256"]
    expected = preamble.encode() + prefix.replace(rename["from"].encode(), rename["to"].encode(), 1) + suffix.encode()
    kp = p / module["source"]
    assert kp.read_bytes() == expected and len(expected) == row["source_bytes"] == 25340
    assert sha(kp) == row["source_sha256"] == K_SHA
    code = d.lean_code(kp.read_text())
    assert re.findall(r"^#check (\S+)\s*$", code, re.M) == SHORT
    assert re.findall(r"^#print axioms (\S+)\s*$", code, re.M) == SHORT
    assert d.source_policy(kp)["declared_theorems"] == module["declarations"]
    assert (p / "review/A214294IndependentHelperAudit.lean").read_text() == d.audit_source(r)
    checks["byte_exact_k8_cut_namespace_closure_reports_and_audit"] = "PASS"

    old_full_path = p / "reference/PatternNormalization35Review.v5.lean"
    assert sha(old_full_path) == OLD_FULL_SHA
    old_full = old_full_path.read_text()
    current = full.decode()
    header = "theorem transposeRaw_parity (i : PatternIndex) :\n    transposeRaw i =\n      if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by\n"
    def split_body(text):
        start = text.index(header) + len(header)
        end = text.index("\n#check transposeRaw_parity", start)
        return text[:start], text[start:end], text[end:]
    oa, ob, oc = split_body(old_full)
    na, nb, nc = split_body(current)
    assert oa == na and oc == nc
    assert len(ob.encode()) == 514 and len(nb.encode()) == 623
    assert nb == (p / "reference/full-v6-PROOF_BODY.txt").read_text()
    inventory = read(p / "reference/full-v6-theorem-inventory.json")["theorems"]
    assert len(inventory) == 26
    assert d.source_policy(full_path)["declared_theorems"] == d.source_policy(old_full_path)["declared_theorems"] == inventory
    assert re.findall(r"^(?:import|set_option|#check|#print) .*$", old_full, re.M) == re.findall(r"^(?:import|set_option|#check|#print) .*$", current, re.M)
    assert sha(p / "reference/full-v6-SOURCE_REVIEW.json") == "1656ea4ae80419c35b5d22e1d0db13376da8f58d049ab58f77c4d01fdd237772"
    assert sha(p / "reference/prefix-source-SOURCE_REVIEW.json") == "7319a0c6822943dd24bc62e86043c3517dcfb2c99892808a363289e9173fcb33"
    checks["full_candidate_only_fifth_body_changed_all_26_headers_and_options_retained"] = "PASS"

    failpath = p / "reference/failed-full-v7-helper-receipt.json"
    assert sha(failpath) == FAILURE_SHA and failpath.stat().st_size == 58062
    failure = read(failpath)
    assert failure["evidence_commit"] == "0dea63e172ab4f85897b0bc35847ee1f88653099"
    assert failure["request_sha256"] == sha(p / "reference/full-v7-helper-request.json") == "c93191fef8350418c16621c751246d4973a9690934f9ee732ef12960601e82d6"
    assert failure["helper_check_passed"] is False and failure["kernel_compile_success"] is False
    assert failure["pinned_inputs_verified"] is True and failure["observed_axiom_report_count"] == 165
    assert failure["diagnostic_audit_scope"] == "successful_modules_only"
    assert failure["diagnostic_failed_modules"] == ["PatternNormalization35Review"]
    rows = {x["module"]: x for x in failure["compile_ledger"]["modules"]}
    failed = rows["PatternNormalization35Review"]
    assert failed == r["previous_bridge_failure"]["termination"]
    assert (failed["source_sha256"], failed["exit_code"], failed["stopped_for"]) == (OLD_FULL_SHA, -15, "module_timeout")
    assert failed["elapsed_seconds"] == 900.351152729 and failed["timeout_seconds"] == 900
    errors = failed["compiler_errors"]
    assert [x["pos"]["line"] for x in errors] == [823, 840, 851, 864]
    assert errors[0]["endPos"]["line"] == 836 and errors[0]["kind"] == "runtime.maxHeartbeats"
    assert "timeout at `whnf`" in errors[0]["data"] and "20000000" in errors[0]["data"]
    assert all("unknown constant 'Packing35.PatternNormalizationReview.transposeRaw_parity'" in x["data"] for x in errors[1:])
    assert failed["json_parse_error_lines"] == [12]
    assert all(v == 0 for k in ["before", "after"] for v in counters(failed["cgroup_memory_events_" + k]).values())
    for m in r["modules"][:2]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"] == m["sha256"]
        assert all(n in failure["axioms"] and set(failure["axioms"][n]) <= d.ALLOWED_AXIOMS for n in m["declarations"])
    assert failure["compile_ledger"]["audit"]["kernel_compile_success"] is True
    checks["actual_v7_primary_heartbeat_cascades_eventual_timeout_zero_memory"] = "PASS"
    checks["actual_v7_sixty_selected_dependency_reports_allowed"] = "PASS"

    parpath = p / "reference/parity-comparison-helper-receipt.json"
    assert sha(parpath) == PARITY_SHA and parpath.stat().st_size == 23358
    parity = read(parpath)
    assert parity["evidence_commit"] == "c071ff6432afb9c87ad57b02fed38ec996c631ae"
    assert parity["request_sha256"] == sha(old / "helper-request.json")
    assert parity["helper_check_passed"] is False and parity["observed_axiom_report_count"] == 64
    assert parity["diagnostic_audit_scope"] == "successful_modules_only"
    prows = {x["module"]: x for x in parity["compile_ledger"]["modules"]}
    j, i = prows["PatternPrefixJReview"], prows["PatternPrefixIReview"]
    assert j == r["previous_parity_comparison"]["candidate_prefix_termination"]
    assert i == r["previous_parity_comparison"]["baseline_prefix_termination"]
    assert j["kernel_compile_success"] is True and j["exit_code"] == 0 and j["elapsed_seconds"] == 25.830270254000027
    assert j["cgroup_memory_events_before"] == j["cgroup_memory_events_after"]
    assert counters(j["cgroup_memory_events_after"])["oom_kill"] == 1
    assert i["kernel_compile_success"] is False and i["exit_code"] == -9 and i["stopped_for"] is None
    assert i["elapsed_seconds"] == 116.50797241399997
    assert counters(i["cgroup_memory_events_before"])["oom_kill"] == 0 and counters(i["cgroup_memory_events_after"])["oom_kill"] == 1
    jnames = before["modules"][3]["declarations"]
    assert len(jnames) == 4 and all(n in parity["axioms"] and set(parity["axioms"][n]) <= d.ALLOWED_AXIOMS for n in jnames)
    checks["actual_j_four_report_pass_i_oom_overall_false_unchanged_cumulative_counters"] = "PASS"
    for name, digest, receipt_hash, run in [
        ("failed-full-v7-artifact-integrity.json", "4120b31ce4678f62cbee32dda7bcb9bc5e81b33b7093c42a718ac49f6d62dd9f", FAILURE_SHA, 47287306446),
        ("parity-comparison-artifact-integrity.json", "d7d33636c0f82be557dd51e3082e9c5cc1de0a24585440bc8ff22881620f7ac0", PARITY_SHA, 47284851292)]:
        f = p / "reference" / name
        assert sha(f) == digest
        integrity = read(f)
        assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"] == receipt_hash and integrity["run_id"] == run
        assert integrity["all_source_and_stdout_stderr_hashes_match"] is True and integrity["all_successful_olean_hashes_match"] is True
    checks["exact_genuine_artifact_integrity_text_references_no_zip_copies"] = "PASS"

    cfg = read(p / "review/runtime-config-delta.json")
    assignments = {"MODULE_HASHES": {m["name"]: m["sha256"] for m in r["modules"]},
                   "MODULE_IMPORTS": {m["name"]: m["imports"] for m in r["modules"]},
                   "ORIGINAL_MODULES": ["Geometry35"], "PACKET_KIND": "hosted_pattern_symbolic_prefix",
                   "PACKET_REVISION": 1, "THEOREM_COUNT": 68, "NEW_THEOREM_COUNT": 8,
                   "DEPENDENCY_THEOREM_COUNT": 60, "MODULE_SECONDS": dict(zip(NAMES, [480, 300, 180]))}
    assert cfg["top_level_assignments"] == assignments and cfg["baseline_packet"] == old.name
    assert cfg["baseline_driver_sha256"] == sha(old / "run_hosted.py")
    original = (old / "run_hosted.py").read_text()
    expected = original
    for node in ast.parse(original).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id in assignments:
            name = node.targets[0].id
            fragment = ast.get_source_segment(original, node)
            assert expected.count(fragment) == 1
            expected = expected.replace(fragment, name + " = " + json.dumps(assignments[name], indent=4), 1)
    replacements = {"Expected the isolated Pattern parity comparison v1 request": "Expected the isolated Pattern symbolic lookup prefix v1 request"}
    assert cfg["replacements"] == replacements
    for a, b in replacements.items():
        assert expected.count(a) == 1
        expected = expected.replace(a, b, 1)
    limitations = []
    for node in ast.walk(ast.parse(expected)):
        if isinstance(node, ast.Dict):
            for key, value in zip(node.keys, node.values):
                if isinstance(key, ast.Constant) and key.value == "limitations":
                    limitations.append(ast.get_source_segment(expected, value))
    assert len(limitations) == 1
    expected = expected.replace(limitations[0], json.dumps(cfg["receipt_limitations"], indent=4), 1)
    assert (p / "run_hosted.py").read_text() == expected
    assert (p / "run_hosted.sh").read_bytes() == (old / "run_hosted.sh").read_bytes()
    assert (d.COMPILE_SECONDS, d.AUDIT_SECONDS, d.RESERVE_BYTES) == (1500, 180, 512 * 1024 * 1024)
    assert d.MODULE_SECONDS == r["resource_policy"]["module_seconds"] == assignments["MODULE_SECONDS"]
    checks["whole_runtime_delta_inventory_identity_scope_only_all_strict_predicates_retained"] = "PASS"
    checks["k180_global1320_plus180_6g_cgroup_source_policy_unchanged"] = "PASS"

    paths = [WORKFLOW] + [REMOTE + "/" + x for x in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]]
    paths += [REMOTE + "/" + m["source"] for m in r["modules"]]
    paths += [REMOTE + "/reference/" + x for x in ["pinned-statement.lean", "lake-manifest.json"]]
    workflow_text = (old / "replay.yml").read_text().replace(old.name, p.name)
    a = workflow_text.index("    paths:\n")
    b = workflow_text.index("\npermissions:", a)
    workflow_text = workflow_text[:a] + "    paths:\n" + "".join("      - " + x + "\n" for x in paths).rstrip("\n") + workflow_text[b:]
    assert (p / "replay.yml").read_text() == workflow_text
    workflow = yaml.load(workflow_text, Loader=yaml.BaseLoader)
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 9
    assert workflow["on"]["push"]["branches"] == ["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["name"] == r["publication"]["workflow_name"] == "C3333 Pattern prefix diagnostics"
    assert workflow["concurrency"] == {"group": "c3333-pattern-prefix-53e3f53c6189", "cancel-in-progress": "false"}
    assert workflow["permissions"] == {"contents": "read"}
    assert r["publication"]["remote_packet"] == REMOTE and r["publication"]["workflow_path"] == WORKFLOW
    checks["nine_exact_trigger_paths_same_owned_group_finalizer_upload_and_permissions"] = "PASS"

    provenance = read(p / "source-provenance.json")
    for name, row in provenance["packet_inputs"].items():
        f = p / name
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in provenance["protected_workspace_files"]:
        f = w / row["path"]
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert manifest_check(old)["sha256"] == BASELINE_MANIFEST
    assert manifest_check(source)["sha256"] == sha(p / "reference/prefix-source-MANIFEST.json") == PREFIX_MANIFEST
    assert manifest_check(full_source)["sha256"] == sha(p / "reference/full-v6-MANIFEST.json") == FULL_MANIFEST
    assert provenance["kernel_checked"] is False and provenance["hosted_jobs_started"] == 0
    for f in p.rglob("*"):
        if f.is_file():
            assert f.suffix != ".zip" and re.search(rb"Automation_[0-9a-f]{32}", f.read_bytes()) is None
    checks["frozen_manifests_provenance_source_reviews_and_privacy"] = "PASS"
    result = {"status": "SYMBOLIC_PREFIX_STATIC_PASS_UNCOMPILED", "packet_kind": r["packet_kind"],
              "packet_revision": 1, "diagnostic_only": True, "module_count": 3, "theorem_count": 68,
              "dependency_theorem_count": 60, "new_theorem_count": 8, "new_mathematical_credit": 0,
              "full_pattern_module_checked": False, "full_bridge_reports_still_required": 191,
              "request_sha256": sha(p / "helper-request.json"), "driver_sha256": sha(p / "run_hosted.py"),
              "workflow_sha256": sha(p / "replay.yml"), "checks": checks,
              "manifest_checked": manifest_check(p) if args.check_manifest else None,
              "lean_executed": False, "kernel_checked": False, "controls_rerun": False,
              "network_requests": 0, "git_writes": 0, "hosted_jobs_started": 0,
              "official_checked": False, "full_root_accepted": False, "publication_ready": False}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
