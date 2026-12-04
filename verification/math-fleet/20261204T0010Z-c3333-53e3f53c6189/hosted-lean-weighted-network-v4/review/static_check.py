#!/usr/bin/env python3
"""Focused offline weighted V4 observed-error repair checks; no Lean, controls or network."""
import argparse
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml

sys.dont_write_bytecode = True
OLD_SOURCE = "2a0935acf91684858fbb2c325afa2757e48f5cb6b46ba7703b916281ef6cf1e9"
NEW_SOURCE = "fa54ee2fdae0f1dd873ed71444dd7fd26ae4573cc3d3222b1b5fb96719f6e628"
FAILURE = "991cd79a99f119dad2b695eb5d03c6aa58ce6407621841e5daf94b500eb18400"
OLD_MANIFEST = "a16152e4d81307743cc3074dcdac5877a83e47154753b445cd0100415255e008"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def manifest_check(folder):
    value = json.loads((folder / "MANIFEST.json").read_text())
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
    p = args.packet.resolve(); w = p.parent
    old = w / "hosted-lean-weighted-network-v3"
    source = w / "c3333-weighted-network-review-v4"
    checks = {}
    for f in p.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"): json.loads(f.read_text())
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("weighted_v4_driver", p / "run_hosted.py")
    d = importlib.util.module_from_spec(spec); spec.loader.exec_module(d)
    r = d.request(p); before = json.loads((old / "helper-request.json").read_text())
    assert r["packet_kind"] == "hosted_weighted_network" and r["packet_revision"] == 4
    assert (d.THEOREM_COUNT, d.DEPENDENCY_THEOREM_COUNT, d.NEW_THEOREM_COUNT) == (65, 54, 11)
    assert [len(m["declarations"]) for m in r["modules"]] == [23, 7, 7, 6, 11, 11]
    assert r["pins"] == before["pins"] == d.PINS
    assert d.ORIGINAL_MODULES == ["Geometry35", "Sinz35", "Encoding35"]
    assert d.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    assert len(r["modules"]) == 6 and r["hosted_job_started"] is False and r["new_modules_kernel_checked"] is False
    for m, prior in zip(r["modules"], before["modules"], strict=True):
        for field in ["name", "source", "imports", "local_imports", "declarations"]:
            assert m[field] == prior[field]
        assert (p / m["source"]).read_bytes() == (w / m["local_review_source"]).read_bytes()
        if m["name"] != "WeightedNetwork35Review":
            assert (p / m["source"]).read_bytes() == (old / prior["source"]).read_bytes()
        if m["name"] in d.ORIGINAL_MODULES:
            for field in ["original_path", "source_commit", "source_repository"]:
                assert m[field] == prior[field]
    name = "derived/WeightedNetwork35Review.lean"
    a = (old / name).read_text(); b = (p / name).read_text()
    update=json.loads((p/"review/update-map.json").read_text())
    changes=update["source_exact_replacements"];assert len(changes)==1
    left,right=next(iter(changes.items()))
    assert len(left.encode())==update["old_replaced_block_bytes"]==212
    assert len(right.encode())==update["new_replaced_block_bytes"]==316
    assert left.startswith("    simp only [crossGates,") and right.startswith("    simp only [crossGates,")
    assert left.endswith(" <;> rfl\n") and right.endswith(" <;> rfl\n")
    assert a.count(left)==1 and a.replace(left,right,1)==b
    assert sha(old/name)==OLD_SOURCE and sha(p/name)==NEW_SOURCE and (p/name).stat().st_size==85202
    assert (p/name).read_bytes()==(source/"WeightedNetwork35Review.lean").read_bytes()
    assert (p/"reference/WeightedNetwork35Review.v3.lean").read_bytes()==(old/name).read_bytes()
    assert re.findall(r"^#print axioms (.+)$", a, re.M) == re.findall(r"^#print axioms (.+)$", b, re.M)
    assert re.search(r"\bset_option\b", d.lean_code(b)) is None
    audit = d.audit_source(r)
    assert audit == (p / "review/A214294IndependentHelperAudit.lean").read_text() == (old / "review/A214294IndependentHelperAudit.lean").read_text()
    checks["same_six_modules_65_statements_imports_pins_and_audit"] = "PASS"
    checks["exact_212_to_316_byte_simp_block_only_and_five_dependency_sources_unchanged"] = "PASS"
    for filename in ["cross-network.json","cross-gates.jsonl","cross-clause-block.cnf"]:
        assert (p/"reference"/filename).read_bytes()==(old/"reference"/filename).read_bytes()
    checks["exact_concrete_gate_and_clause_reference_bytes_retained"]="PASS"
    all_dependency_names=[n for m in r["modules"][:5] for n in m["declarations"]]
    raw=p/"reference/failed-weighted-v3-helper-receipt.json"
    assert sha(raw)==FAILURE and raw.stat().st_size==38265
    failure=json.loads(raw.read_text())
    assert failure["helper_check_passed"] is False and failure["pinned_inputs_verified"] is True
    assert failure["evidence_commit"]=="14c3bb0c2165e2e320a59a52ae65af3c6d85ffa4"
    assert failure["request_sha256"]==sha(old/"helper-request.json")
    assert failure["diagnostic_failed_modules"]==["WeightedNetwork35Review"] and failure["diagnostic_skipped_modules"]==[]
    assert failure["diagnostic_audit_scope"]=="successful_modules_only" and failure["observed_axiom_report_count"]==54
    assert failure["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows={row["module"]:row for row in failure["compile_ledger"]["modules"]}
    assert set(failure["axioms"])==set(all_dependency_names)
    for m in r["modules"][:5]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"]==m["sha256"]
        assert all(set(failure["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    failed=rows["WeightedNetwork35Review"]
    assert failed["exit_code"]==1 and failed["stopped_for"] is None and failed["source_sha256"]==OLD_SOURCE
    assert failed["elapsed_seconds"]==36.634423639999994 and failed["timeout_seconds"]==300
    errors=failed["compiler_errors"]
    assert len(errors)==1 and errors[0]["pos"]=={"line":1416,"column":43}
    assert errors[0]["data"].startswith("Tactic `rfl` failed:") and "List.foldr" in errors[0]["data"]
    for field in ["cgroup_memory_events_before","cgroup_memory_events_after"]:
        assert all(int(line.split()[1])==0 for line in failed[field].splitlines())
    integrity=json.loads((p/"reference/failed-weighted-v3-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==FAILURE
    assert integrity["run_id"]==47286988679 and integrity["commit"]==failure["evidence_commit"]
    assert integrity["zip_bytes"]==1138133 and integrity["zip_sha256"]=="0a200268362d7c06dd32c80f31b8b51320342529caaac1be8decce06508b35bc"
    assert sha(p/"reference/failed-weighted-v3-artifact-integrity.json")=="05f18fe4a04b2fdd32946c53e4cf663f3fc1fba03e77d9198682a9835ba70363"
    checks["genuine_v3_single_rfl_error_1416_43_zero_memory_events_and_54_dependency_reports"]="PASS"
    signed_raw=p/"reference/actual-signed-v2-helper-receipt.json"
    assert sha(signed_raw)=="dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8"
    signed=json.loads(signed_raw.read_text())
    assert signed["helper_check_passed"] is True and signed["observed_axiom_report_count"]==54
    assert signed["diagnostic_audit_scope"]=="all_modules" and set(signed["axioms"])==set(all_dependency_names)
    for m in r["modules"][:5]:
        assert signed["source_sha256"][m["name"]]==m["sha256"]
        assert all(set(signed["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    integrity=json.loads((p/"reference/actual-signed-v2-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==sha(signed_raw)
    checks["genuine_signed_v2_full_success_and_bounded_integrity_references"]="PASS"
    delta = {OLD_SOURCE: NEW_SOURCE, "PACKET_REVISION = 3": "PACKET_REVISION = 4",
             "Expected the isolated weighted network v3 request": "Expected the isolated weighted network v4 request"}
    assert json.loads((p / "review/update-map.json").read_text())["driver_exact_replacements"] == delta
    expected = (old / "run_hosted.py").read_text()
    for left, right in delta.items():
        assert expected.count(left) == 1
        expected = expected.replace(left, right, 1)
    assert (p / "run_hosted.py").read_text() == expected
    assert (p / "run_hosted.sh").read_bytes() == (old / "run_hosted.sh").read_bytes()
    assert d.COMPILE_SECONDS == 1500 and d.AUDIT_SECONDS == 180 and d.MODULE_SECONDS["WeightedNetwork35Review"] == 300
    assert d.RESERVE_BYTES == 512 * 1024 * 1024
    checks["whole_driver_only_three_metadata_changes_same_strict_gates_and_caps"] = "PASS"
    expected = (old / "replay.yml").read_text().replace("hosted-lean-weighted-network-v3", "hosted-lean-weighted-network-v4")
    assert (p / "replay.yml").read_text() == expected
    workflow = yaml.load(expected, Loader=yaml.BaseLoader)
    remote = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-weighted-network-v4"
    paths = [".github/workflows/c3333-weighted-network.yml"] + [remote + "/" + n for n in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]]
    paths += [remote + "/" + m["source"] for m in r["modules"]] + [remote + "/reference/" + n for n in ["pinned-statement.lean", "lake-manifest.json"]]
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 12 and r["publication"]["remote_packet"] == remote
    assert workflow["on"]["push"]["branches"] == ["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["concurrency"] == {"group": "c3333-weighted-network-53e3f53c6189", "cancel-in-progress": "false"}
    assert workflow["permissions"] == {"contents": "read"}
    checks["workflow_prefix_only_twelve_exact_paths_same_finalizer_and_group"] = "PASS"
    provenance = json.loads((p / "source-provenance.json").read_text())
    for name, row in provenance["packet_inputs"].items():
        f = p / name
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in provenance["protected_workspace_files"]:
        f = w / row["path"]
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert manifest_check(old)["sha256"] == OLD_MANIFEST
    assert manifest_check(source)["sha256"] == provenance["repair_source_manifest_sha256"] == "ad66b9df16b6b7644353450419fbbd035328667edd69905bae16a6ea5714312b"
    assert (p / "reference/weighted-source-v4-MANIFEST.json").read_bytes() == (source / "MANIFEST.json").read_bytes()
    for f in p.rglob("*"):
        if f.is_file(): assert re.search(rb"Automation_[0-9a-f]{32}", f.read_bytes()) is None
    assert sha(p/"reference/weighted-source-v4-SOURCE_REVIEW.json")==provenance["independent_source_review_sha256"]=="5f6f6e696c9213ada34b253da65d5be77c872a54c6ada92fa008cfcd0d494f42"
    assert (p/"reference/weighted-source-v4-SOURCE_REVIEW.json").read_bytes()==(w/"WEIGHTED-NETWORK-V4-SOURCE-REVIEW.json").read_bytes()
    assert (p/"reference/weighted-source-v4.diff").read_bytes()==(source/"source.diff").read_bytes()
    checks["independent_source_review_and_exact_repair_diff_bound"]="PASS"
    checks["frozen_source_provenance_and_protected_manifests"] = "PASS"
    result = {"status": "WEIGHTED_V4_FOCUSED_STATIC_PASS_REPAIR_UNCOMPILED", "packet_revision": 4,
        "module_count": 6, "theorem_count": 65, "dependency_theorem_count": 54, "new_theorem_count": 11,
        "request_sha256": sha(p / "helper-request.json"), "driver_sha256": sha(p / "run_hosted.py"),
        "workflow_sha256": sha(p / "replay.yml"), "checks": checks,
        "manifest_checked": manifest_check(p) if args.check_manifest else None,
        "lean_executed": False, "kernel_checked": False, "controls_rerun": False, "network_requests": 0,
        "git_writes": 0, "hosted_jobs_started": 0, "official_checked": False, "full_root_accepted": False, "publication_ready": False}
    if args.output: args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__": main()
