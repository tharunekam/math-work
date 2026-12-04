#!/usr/bin/env python3
"""Check both accepted parent requests and the exact 10-module q0 extension request offline."""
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
PACKET = Path(__file__).resolve().parent.parent
ROOT = PACKET.parent
FOLD = ROOT / "hosted-lean-cross-fold-v4"
Q0 = ROOT / "hosted-lean-q0-axis0-v1"
SOURCE = ROOT / "c3333-q0-axis0-extension-v1"
SOURCE_PIN = "740bbd867424bd21cdb355d145f63d8c56953007f17b85a57ab55abc431f7958"
SOURCE_MANIFEST = "9fc8fb9e0215a2ec2428d4b8c1ed4d0c9bfcae90cf2397c27518e028f74ce86f"
PARENTS = [
    ("fold", FOLD, 47297606184, 144920911633, "ba9e679907b114a5ddcdc6fbcf357bf08185dc79",
     "6370f3bb48163eddd53d0d1b48fef70b3add2f17ce78a72e6604544b31e4851e", 8, 87),
    ("q0", Q0, 47299422591, 144926933943, "024918ddebd1e5f9b6abd285f0a622624a5d4c7b",
     "2039c3df9d723d33723e1184b142521fa56d420cda19bd522fb31b645af5933c", 6, 64),
]


def read(path):
    return json.loads(path.read_bytes())


def meta(path):
    data = path.read_bytes()
    return {"bytes":len(data), "sha256":hashlib.sha256(data).hexdigest()}


def manifest(folder):
    file = folder / "MANIFEST.json"
    index = read(file)
    files = set()
    for row in index["files"]:
        name = row["path"]
        rel = Path(name)
        assert not rel.is_absolute() and ".." not in rel.parts and name not in files
        files.add(name)
        assert not (folder / rel).is_symlink()
        assert meta(folder / rel) == {k:row[k] for k in ["bytes","sha256"]}
    assert {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()} == files | {"MANIFEST.json"}
    return meta(file)


def accepted_parent(gate, label, parent, run_id, job_id, commit, pin, count, reports, allowed):
    ref = PACKET / "reference"
    obs = ROOT / "bridge-observations" / str(run_id)
    sources = {"receipt":obs / "recovered/research-helper-receipt.json",
               "recovery":obs / "recovered/receipt-readback.json", "integrity":obs / "artifact-integrity.json",
               "identity":obs / "expected-identity.json", "request":parent / "helper-request.json",
               "MANIFEST":parent / "MANIFEST.json"}
    for key, path in sources.items():
        assert (ref / f"{label}-{key}.json").read_bytes() == path.read_bytes()
    req, raw = read(sources["request"]), read(sources["receipt"])
    recovery, integrity, identity = (read(sources[k]) for k in ["recovery","integrity","identity"])
    assert gate["label"] == label and gate["packet"] == parent.name
    assert gate["run_id"] == recovery["run_id"] == integrity["run_id"] == identity["run_id"] == run_id
    assert gate["job_id"] == recovery["job_id"] == identity["job_id"] == job_id
    assert raw["evidence_commit"] == gate["evidence_commit"] == recovery["commit"] == integrity["commit"] == commit
    assert meta(sources["receipt"])["sha256"] == gate["receipt_sha256"] == recovery["receipt_sha256"] == integrity["raw_receipt_sha256"] == pin
    assert meta(sources["request"])["sha256"] == raw["request_sha256"] == recovery["input_sha256"]["request"] == gate["request_sha256"]
    assert recovery["expected_identity"] == identity and identity["workflow_path"] == req["publication"]["workflow_path"]
    assert recovery["passed"] and len(recovery["gates"]) == 23 and all(x is True for x in recovery["gates"].values()) and not recovery["failed_gates"]
    assert meta(sources["integrity"])["sha256"] == gate["integrity_sha256"] and meta(sources["recovery"])["sha256"] == gate["recovery_sha256"]
    assert integrity["integrity_passed"] and integrity["hosted_helper_check_passed"] and integrity["exact_console_receipt_matches_artifact"]
    assert integrity["all_source_and_stdout_stderr_hashes_match"] and integrity["all_successful_olean_hashes_match"]
    assert integrity["request_driver_shell_match_frozen_packet"] and integrity["compile_ledger_exactly_matches"]
    assert integrity["zip_sha256"] == gate["artifact_sha256"] and integrity["zip_bytes"] == gate["artifact_bytes"]
    assert integrity["artifact_id"] == gate["artifact_id"] and not integrity["failed_modules"] and not integrity["skipped_modules"]
    assert raw["helper_check_passed"] and raw["pinned_inputs_verified"] and raw["axioms_allowed"] and raw["kernel_compile_success"]
    assert raw["pins"] == req["pins"] and raw["exit_code"] == 0
    assert raw["module_count"] == gate["module_count"] == count
    assert raw["theorem_count"] == gate["report_count"] == integrity["axiom_report_count"] == reports
    assert raw["observed_axiom_report_count"] == reports and raw["diagnostic_audit_scope"] == integrity["audit_scope"] == "all_modules"
    assert raw["missing_axiom_reports"] == raw["duplicate_axiom_reports"] == raw["audit_json_parse_error_lines"] == []
    ledger = raw["compile_ledger"]
    declared = [n for m in req["modules"] for n in m["declarations"]]
    assert ledger["all_modules_compiled"] and ledger["audit"]["kernel_compile_success"]
    assert ledger["audit_module_names"] == [m["name"] for m in req["modules"]] and ledger["audit_theorem_names"] == declared
    assert len(set(declared)) == reports and set(raw["axioms"]) == set(declared)
    assert all(set(a) <= allowed for a in raw["axioms"].values())
    for m, row in zip(req["modules"], ledger["modules"], strict=True):
        assert row["module"] == m["name"] and row["source_sha256"] == raw["source_sha256"][m["name"]] == m["sha256"]
        assert row["kernel_compile_success"] and row["exit_code"] == 0 and row["stopped_for"] is None
        assert not row["compiler_errors"] and row["olean_sha256"]
        assert meta(parent / m["source"]) == {k:m[k] for k in ["bytes","sha256"]}
    return req


def verify():
    checks = {}
    for file in PACKET.rglob("*.py"):
        ast.parse(file.read_text())
    for file in PACKET.rglob("*.json"):
        read(file)
    subprocess.run(["bash","-n",str(PACKET / "run_hosted.sh")],check=True,timeout=10)
    spec = importlib.util.spec_from_file_location("q0_extension_hosted_driver", PACKET / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(PACKET)
    assert (driver.PACKET_KIND,driver.PACKET_REVISION) == ("hosted_q0_axis0_extension",1)
    assert (driver.THEOREM_COUNT,driver.DEPENDENCY_THEOREM_COUNT,driver.NEW_THEOREM_COUNT) == (102,97,5)
    assert driver.ALLOWED_AXIOMS == {"propext","Classical.choice","Quot.sound"}
    assert driver.ORIGINAL_MODULES == ["Geometry35","Sinz35","Encoding35"]
    checks["source_policy_syntax_original_three_authentication_and_pinned_request"] = "PASS"
    gates = request["accepted_dependency_runs"]
    parents = [accepted_parent(gate,*config,driver.ALLOWED_AXIOMS) for gate,config in zip(gates,PARENTS,strict=True)]
    checks["genuine_full_fold_8_87_and_q0_6_64_receipts_recovery_and_artifact_gates"] = "PASS"
    seen, common = {}, []
    for prior, config in zip(parents,PARENTS,strict=True):
        assert prior["pins"] == request["pins"] == driver.PINS
        for m in prior["modules"]:
            if m["name"] in seen:
                first = seen[m["name"]][0]
                assert all(first[k] == m[k] for k in ["source","sha256","bytes","declarations","imports","local_imports"])
                common.extend(m["declarations"])
            else:
                seen[m["name"]] = (m,config[1])
    mods = request["modules"]
    assert [m["name"] for m in mods[:-1]] == list(seen) and len(seen) == 9 and len(set(common)) == 54
    for m in mods[:-1]:
        old,parent = seen[m["name"]]
        assert all(m[k] == old[k] for k in ["source","sha256","bytes","imports","local_imports","declarations"])
        assert (PACKET / m["source"]).read_bytes() == (parent / old["source"]).read_bytes()
    assert [len(m["declarations"]) for m in mods] == [23,7,7,6,11,11,9,13,10,5]
    names = [n for m in mods for n in m["declarations"]]
    assert len(names) == len(set(names)) == 102
    checks["nine_accepted_exact_dependencies_97_distinct_reports_54_overlap"] = "PASS"
    source = mods[-1]
    assert manifest(SOURCE)["sha256"] == SOURCE_MANIFEST
    assert source["sha256"] == SOURCE_PIN and source["local_review_manifest_sha256"] == SOURCE_MANIFEST
    assert source["imports"] == ["CrossFold35Review","Q0Axis0Soundness35Review"]
    assert (PACKET / source["source"]).read_bytes() == (SOURCE / "Q0Axis0Extension35Review.lean").read_bytes()
    assert source["declarations"] == read(SOURCE / "MANIFEST.json")["all_theorems"]
    assert "set_option" not in driver.lean_code((PACKET / source["source"]).read_text())
    audit = driver.audit_source(request)
    assert audit == (PACKET / "review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^#print axioms (\S+)$",audit,re.M) == names
    assert request["concrete_network"]["exact_clause_rows"] == [62339,62967]
    for key in ["new_modules_kernel_checked","hosted_job_started","official_checked","full_root_accepted","publication_ready"]:
        assert request[key] is False
    checks["frozen_five_extension_names_exact_clause_scope_and_complete_audit"] = "PASS"

    replacements = read(PACKET / "review/update-map.json")
    old = (FOLD / "run_hosted.py").read_text()
    expected = old
    for before, after in replacements["driver_exact_replacements"].items():
        assert expected.count(before) == 1
        expected = expected.replace(before,after,1)
    actual = (PACKET / "run_hosted.py").read_text()
    assert actual == expected
    def runtime_structure(text):
        tree = ast.parse(text)
        metadata = {"MODULE_HASHES","MODULE_IMPORTS","MODULE_SECONDS","PACKET_KIND","PACKET_REVISION",
                    "THEOREM_COUNT","NEW_THEOREM_COUNT","DEPENDENCY_THEOREM_COUNT"}
        for node in tree.body:
            if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in metadata:
                node.value = ast.Constant("inventory")
        for node in ast.walk(tree):
            if isinstance(node,ast.Dict):
                for i,key in enumerate(node.keys):
                    if isinstance(key,ast.Constant) and key.value == "limitations":
                        node.values[i] = ast.Constant("descriptive scope")
            if isinstance(node,ast.Constant) and isinstance(node.value,str) and (
                    node.value.startswith("Expected the isolated ") or node.value.startswith("Expected exactly ")):
                node.value = "inventory validation message"
        return ast.dump(tree)
    assert runtime_structure(actual) == runtime_structure(old)
    assert (PACKET / "run_hosted.sh").read_bytes() == (FOLD / "run_hosted.sh").read_bytes()
    assert all((PACKET / "reference" / n).read_bytes() == (FOLD / "reference" / n).read_bytes()
               for n in ["lake-manifest.json","pinned-statement.lean"])
    assert list(driver.MODULE_SECONDS.values()) == [480,480,480,120,300,300,180,180,300,180]
    assert (driver.COMPILE_SECONDS,driver.AUDIT_SECONDS) == (1500,180)
    assert "--memory 6g --cpus 2" in (PACKET / "run_hosted.sh").read_text()
    checks["whole_driver_runtime_and_strict_acceptance_predicates_unchanged"] = "PASS"
    previous = (FOLD / "replay.yml").read_text()
    for before,after in replacements["workflow_replacements"].items():
        previous = previous.replace(before,after)
    remote = request["publication"]["remote_packet"]
    anchor = "      - "+remote+"/derived/CrossFold35Review.lean\n"
    assert previous.count(anchor) == 1
    expected = previous.replace(anchor,anchor+"".join("      - "+remote+"/"+m["source"]+"\n" for m in mods[-2:]))
    wf = (PACKET / "replay.yml").read_text()
    assert wf == expected
    parsed = yaml.load(wf,Loader=yaml.BaseLoader)
    assert parsed["name"] == "C3333 q0 axis0 constructive extension"
    assert parsed["concurrency"] == {"group":"c3333-q0-axis0-extension-53e3f53c6189","cancel-in-progress":"false"}
    filenames = ["run_hosted.py","run_hosted.sh","helper-request.json"]+[m["source"] for m in mods]+["reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert parsed["on"]["push"]["paths"] == [".github/workflows/c3333-q0-axis0-extension.yml"]+[remote+"/"+n for n in filenames]
    assert len(parsed["on"]["push"]["paths"]) == 16 and parsed["permissions"] == {"contents":"read"}
    checks["dedicated_workflow_group_16_exact_triggers_strict_finalizer"] = "PASS"
    for path in PACKET.rglob("*"):
        if path.is_file():
            assert path.suffix not in {".zip",".gz"} and not re.search(rb"Automation_[0-9a-f]{32}",path.read_bytes())
    provenance = read(PACKET / "source-provenance.json")
    for name,details in provenance["packet_inputs"].items():
        assert meta(PACKET / name) == details
    checks["prepared_text_and_source_provenance_pins"] = "PASS"
    return {"status":"STATIC_PASS", "checks":checks, "module_count":10, "theorem_count":102,
            "existing_module_count":9,"accepted_dependency_reports":97,"new_pending_reports":5,
            "request_sha256":meta(PACKET/"helper-request.json")["sha256"],"driver_sha256":meta(PACKET/"run_hosted.py")["sha256"],
            "workflow_sha256":meta(PACKET/"replay.yml")["sha256"],"lean_executed":False,"hosted_job_started":False,
            "official_checked":False,"full_root_accepted":False,"publication_ready":False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-manifest",action="store_true")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    result = verify()
    if args.check_manifest:
        result["manifest_checked"] = manifest(PACKET)
    output = json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(output)
    print(output,end="")
