#!/usr/bin/env python3
"""Focused offline weighted V3 formula-proof repair checks; no Lean, controls or network."""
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
OLD_SOURCE = "cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730"
NEW_SOURCE = "2a0935acf91684858fbb2c325afa2757e48f5cb6b46ba7703b916281ef6cf1e9"
FAILURE = "d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa"
OLD_MANIFEST = "00eab986b7b7dba5133b5cd07b1ef2d71eda32fbc82448268d07c34910c75f04"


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
    old = w / "hosted-lean-weighted-network-v2"
    source = w / "c3333-weighted-network-review-v3"
    checks = {}
    for f in p.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"): json.loads(f.read_text())
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("weighted_v3_driver", p / "run_hosted.py")
    d = importlib.util.module_from_spec(spec); spec.loader.exec_module(d)
    r = d.request(p); before = json.loads((old / "helper-request.json").read_text())
    assert r["packet_kind"] == "hosted_weighted_network" and r["packet_revision"] == 3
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
    begin="theorem cross_formula_eq :";end="\ntheorem cross_units_iff"
    assert a.count(begin)==b.count(begin)==a.count(end)==b.count(end)==1
    prefix_a,rest_a=a.split(begin,1);prefix_b,rest_b=b.split(begin,1)
    proof_a,suffix_a=rest_a.split(end,1);proof_b,suffix_b=rest_b.split(end,1)
    assert prefix_a==prefix_b and suffix_a==suffix_b
    assert proof_a.split(":= by",1)[0]==proof_b.split(":= by",1)[0]
    assert proof_a != proof_b
    assert sha(old/name)==OLD_SOURCE and sha(p/name)==NEW_SOURCE
    assert (p/name).read_bytes()==(source/"WeightedNetwork35Review.lean").read_bytes()
    assert (p/"reference/WeightedNetwork35Review.v2.lean").read_bytes()==(old/name).read_bytes()
    assert re.findall(r"^#print axioms (.+)$", a, re.M) == re.findall(r"^#print axioms (.+)$", b, re.M)
    assert re.search(r"\bset_option\b", d.lean_code(b)) is None
    audit = d.audit_source(r)
    assert audit == (p / "review/A214294IndependentHelperAudit.lean").read_text() == (old / "review/A214294IndependentHelperAudit.lean").read_text()
    checks["same_six_modules_65_statements_imports_pins_and_audit"] = "PASS"
    checks["only_cross_formula_eq_body_changed_and_five_dependency_sources_unchanged"] = "PASS"
    for filename in ["cross-network.json","cross-gates.jsonl","cross-clause-block.cnf"]:
        assert (p/"reference"/filename).read_bytes()==(old/"reference"/filename).read_bytes()
    checks["exact_concrete_gate_and_clause_reference_bytes_retained"]="PASS"
    all_dependency_names=[n for m in r["modules"][:5] for n in m["declarations"]]
    raw=p/"reference/failed-weighted-v2-helper-receipt.json"
    assert sha(raw)==FAILURE and raw.stat().st_size==23772
    failure=json.loads(raw.read_text())
    assert failure["helper_check_passed"] is False and failure["pinned_inputs_verified"] is True
    assert failure["evidence_commit"]=="59aef16cf812f8cc2c9683643b30ae83f4a2c7fe"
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
    assert failed["exit_code"]==-9 and failed["stopped_for"] is None and failed["source_sha256"]==OLD_SOURCE
    assert failed["elapsed_seconds"]==214.57228691699999 and failed["timeout_seconds"]==300
    assert failed["compiler_errors"]==[] and failed["stdout_sha256"]==failed["stderr_sha256"]==hashlib.sha256(b"").hexdigest()
    counters=lambda value:{line.split()[0]:int(line.split()[1]) for line in value.splitlines()}
    start,finish=counters(failed["cgroup_memory_events_before"]),counters(failed["cgroup_memory_events_after"])
    assert (start["max"],start["oom"],start["oom_kill"],finish["max"],finish["oom"],finish["oom_kill"])==(0,0,0,7572,34,1)
    integrity=json.loads((p/"reference/failed-weighted-v2-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==FAILURE
    assert integrity["zip_bytes"]==1123284 and integrity["zip_sha256"]=="bfd5f9895d3d450c05551d2c078b381228114cd289d662837274e56d8ce702ca"
    checks["genuine_full_weighted_v2_oom_failure_and_54_dependency_reports"]="PASS"
    prefix_raw=p/"reference/failed-weighted-prefix-v1-helper-receipt.json"
    prefix_sha="8919536693dea356ef3fa91813c0ff5f707b0515dbc7ba4f5bf88e67f1ebc858"
    assert sha(prefix_raw)==prefix_sha and prefix_raw.stat().st_size==28775
    prefix=json.loads(prefix_raw.read_text());prefix_request=json.loads((p/"reference/weighted-prefix-v1-helper-request.json").read_text())
    assert prefix["helper_check_passed"] is False and prefix["pinned_inputs_verified"] is True
    assert prefix["evidence_commit"]=="197ebe635f698d036ed585f5a290cb0df6af26c0"
    assert prefix["request_sha256"]==sha(p/"reference/weighted-prefix-v1-helper-request.json")=="81a1e68d5b09c3ea74df33804766f9bc625974ef5e4b78e6cdf087ac9fa47e7d"
    assert prefix["diagnostic_failed_modules"]==["WeightedNetwork35ReviewPrefixC"] and prefix["diagnostic_skipped_modules"]==[]
    assert prefix["observed_axiom_report_count"]==62 and prefix["diagnostic_audit_scope"]=="successful_modules_only"
    rows={row["module"]:row for row in prefix["compile_ledger"]["modules"]}
    for m in r["modules"][:5]:
        row=rows[m["name"]];assert row["kernel_compile_success"] is True and row["source_sha256"]==m["sha256"]
        assert all(n in prefix["axioms"] and set(prefix["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    for tag,elapsed in [("A",19.215513680000015),("B",23.81909016999998)]:
        module=next(m for m in prefix_request["modules"] if m["name"]=="WeightedNetwork35ReviewPrefix"+tag)
        row=rows[module["name"]];assert row["kernel_compile_success"] is True and row["source_sha256"]==module["sha256"]
        assert row["exit_code"]==0 and row["stopped_for"] is None and row["elapsed_seconds"]==elapsed
        assert all(n in prefix["axioms"] and set(prefix["axioms"][n])<=d.ALLOWED_AXIOMS for n in module["declarations"])
    row=rows["WeightedNetwork35ReviewPrefixC"]
    assert row["source_sha256"]=="df5678a1a3067d2a3ff6d12c53ed4dd90c6b3ba406e2caa6e29601a41a146416"
    assert row["exit_code"]==-15 and row["stopped_for"]=="module_timeout" and row["timeout_seconds"]==180
    assert row["elapsed_seconds"]==180.81880164799998 and row["compiler_errors"]==[]
    assert row["stdout_sha256"]==row["stderr_sha256"]==hashlib.sha256(b"").hexdigest()
    start,finish=counters(row["cgroup_memory_events_before"]),counters(row["cgroup_memory_events_after"])
    assert (start["max"],start["oom"],start["oom_kill"],finish["max"],finish["oom"],finish["oom_kill"])==(0,0,0,5214,0,0)
    integrity=json.loads((p/"reference/failed-weighted-prefix-v1-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==prefix_sha
    assert integrity["zip_bytes"]==7682676 and integrity["zip_sha256"]=="7c7b25200a8d493c595f3bee6e64843903225dd85463c9b8d2fd2b72c44aa9c1"
    assert set(prefix["axioms"]).isdisjoint(r["modules"][-1]["declarations"])
    checks["actual_prefix_a_b_pass_c_timeout_zero_oom_kill_and_no_full_module_credit"]="PASS"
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
    delta = {OLD_SOURCE: NEW_SOURCE, "PACKET_REVISION = 2": "PACKET_REVISION = 3",
             "Expected the isolated weighted network v2 request": "Expected the isolated weighted network v3 request"}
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
    expected = (old / "replay.yml").read_text().replace("hosted-lean-weighted-network-v2", "hosted-lean-weighted-network-v3")
    assert (p / "replay.yml").read_text() == expected
    workflow = yaml.load(expected, Loader=yaml.BaseLoader)
    remote = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-weighted-network-v3"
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
    assert manifest_check(source)["sha256"] == provenance["repair_source_manifest_sha256"] == "83202eed6b1d5520092829b64f2b3e38723ec01572afa8bc73c016ba746f3147"
    assert (p / "reference/weighted-source-v3-MANIFEST.json").read_bytes() == (source / "MANIFEST.json").read_bytes()
    for f in p.rglob("*"):
        if f.is_file(): assert re.search(rb"Automation_[0-9a-f]{32}", f.read_bytes()) is None
    assert sha(p/"reference/weighted-source-v3-SOURCE_REVIEW.json")==provenance["independent_source_review_sha256"]=="e2ba9d7040e837b37f8ff2a955c335bc80e475bc35cb0921a8a56a5e59a5d15c"
    assert (p/"reference/weighted-source-v3-SOURCE_REVIEW.json").read_bytes()==(w/"WEIGHTED-NETWORK-V3-SOURCE-REVIEW.json").read_bytes()
    assert (p/"reference/weighted-source-v3.diff").read_bytes()==(source/"source.diff").read_bytes()
    checks["independent_source_review_and_exact_repair_diff_bound"]="PASS"
    checks["frozen_source_provenance_and_protected_manifests"] = "PASS"
    result = {"status": "WEIGHTED_V3_FOCUSED_STATIC_PASS_REPAIR_UNCOMPILED", "packet_revision": 3,
        "module_count": 6, "theorem_count": 65, "dependency_theorem_count": 54, "new_theorem_count": 11,
        "request_sha256": sha(p / "helper-request.json"), "driver_sha256": sha(p / "run_hosted.py"),
        "workflow_sha256": sha(p / "replay.yml"), "checks": checks,
        "manifest_checked": manifest_check(p) if args.check_manifest else None,
        "lean_executed": False, "kernel_checked": False, "controls_rerun": False, "network_requests": 0,
        "git_writes": 0, "hosted_jobs_started": 0, "official_checked": False, "full_root_accepted": False, "publication_ready": False}
    if args.output: args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__": main()
