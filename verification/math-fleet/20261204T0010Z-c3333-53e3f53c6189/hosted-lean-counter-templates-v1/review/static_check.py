#!/usr/bin/env python3
"""Check two pending template modules against their accepted generic dependency."""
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
P = Path(__file__).resolve().parents[1]
W = P.parent
BASE = W / "hosted-lean-counter-ledger-v1"
Q0 = W / "hosted-lean-q0-axis0-v1"
BASE_MF = "1369c2d64a6035babc249bc366116e2336063f314b5865e9ac08c063340f3ccb"
Q0_MF = "837b06bd77c9da67051613f22d3dcea158750a1b4bb78e6aafd1d8f23c07cd7b"
MODULES = ["CounterTemplateInstances35Review", "CounterTerminals35Review"]
SOURCE_FILES = ["c3333-counter-template-instances-v1", "c3333-counter-terminals-v1"]
SOURCE_DIGESTS = [
    "16499133494777b37f836b060c755758418cc3cf2de8f231e2d841f20c16589a",
    "3ac1fd4516a1489047640c4daedaf5569bdafcc61a84054447516288e46589d2",
]
NAMES = [
    ["area_incidence", "axis_incidence", "occurrence_lengths", "incidence_map",
     "area_substituted_conservation", "axis_substituted_conservation"],
    ["area_terminal_iff", "area_substitution_iff", "axis_terminal_iff", "axis_substitution_iff"],
]
NAMESPACES = ["Packing35.CounterTemplateInstancesReview.", "Packing35.CounterTerminalsReview."]
IMPORTS = [["CounterLedgerConservation35Review"], ["SignedGateAssembly35Review"]]


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def trusted_checker(folder, pin, reference):
    assert sha(folder / "MANIFEST.json") == pin
    name = "review/static_check.py"
    row = next(r for r in read(folder / "MANIFEST.json")["files"] if r["path"] == name)
    assert sha(folder / name) == row["sha256"]
    return load(folder / name, reference)


def replace_once(text, before, after):
    assert text.count(before) == 1, before
    return text.replace(before, after)


def verify(check_seal=False):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    old = trusted_checker(Q0, Q0_MF, "templates_prior_q0_checks")
    old.check_manifest(BASE, BASE_MF)
    checks = {}
    for path in P.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    for path in P.rglob("*.json"):
        read(path)
    subprocess.run(["bash", "-n", str(P / "run_hosted.sh")], check=True, timeout=10)
    prov = read(P / "source-provenance.json")
    for alias, row in prov["reference_inputs"].items():
        copy = P / "reference" / alias
        assert copy.read_bytes() == (W / row["workspace_path"]).read_bytes()
        assert sha(copy) == row["sha256"] and copy.stat().st_size == row["bytes"]
    checks["source_syntax_reference_bytes_and_accepted_runtime_manifest"] = "PASS"
    req = read(P / "helper-request.json")
    prior = req["previous_dependency_receipt"]
    signed = old.check_prior(P / "reference", "generic-v1", BASE, 47301375711,
        "b3fe9521e0a84d667dbd1a1d17510afb67c3a34c",
        "3ca475fd8b4861ff204548d709d4a60ca2e9b96a66f2ed5dc987ab0553eb4643",
        prior["artifact_integrity_sha256"])
    assert len(signed["modules"]) == 6 and sum(len(m["declarations"]) for m in signed["modules"]) == 56
    old_raw = read(P / "reference/generic-v1-receipt.json")
    old_int = read(P / "reference/generic-v1-integrity.json")
    ident = read(P / "reference/generic-v1-identity.json")
    assert prior["run_id"] == ident["run_id"] == 47301375711 and prior["job_id"] == ident["job_id"] == 144933482775
    assert old_int["zip_sha256"] == "b0a042064862b1c9e126bd34e99d8b168f846f42c951a8ac0ec646f343067e94"
    assert old_int["artifact_id"] == 15825276901 and old_int["zip_bytes"] == 1220240
    assert prior["receipt_sha256"] == old_int["raw_receipt_sha256"]
    checks["actual_generic_6_56_source_ledger_artifact_and_all_recovery_gates"] = "PASS"
    driver = load(P / "run_hosted.py", "combined_template_driver")
    assert driver.request(P) == req
    assert req["pins"] == signed["pins"] == driver.PINS
    assert req["modules"][:6] == signed["modules"]
    assert [len(m["declarations"]) for m in req["modules"]] == [23,7,7,6,11,2,6,4]
    for m in req["modules"][:6]:
        assert (P / m["source"]).read_bytes() == (BASE / m["source"]).read_bytes()
        assert sha(P / m["source"]) == old_raw["source_sha256"][m["name"]]
    for j, m in enumerate(req["modules"][6:]):
        folder = W / SOURCE_FILES[j]
        manifest_pin = req["source_manifest_sha256"][SOURCE_FILES[j]]
        old.check_manifest(folder, manifest_pin)
        assert m["name"] == MODULES[j] and m["sha256"] == SOURCE_DIGESTS[j]
        assert m["local_review_manifest_sha256"] == manifest_pin
        assert m["independent_source_review_sha256"] == sha(folder / "SOURCE-REVIEW.json")
        assert (P / m["source"]).read_bytes() == (folder / (m["name"]+".lean")).read_bytes()
        assert m["imports"] == m["local_imports"] == IMPORTS[j]
        assert m["declarations"] == [NAMESPACES[j]+s for s in NAMES[j]]
        assert re.findall(r"^#print axioms (\S+)$", (P/m["source"]).read_text(), re.M) == NAMES[j]
    assert req["packet_kind"] == "hosted_counter_templates" and req["packet_revision"] == 1
    assert (driver.THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT, driver.NEW_THEOREM_COUNT) == (66,56,10)
    assert driver.audit_source(req) == (P / "review/A214294IndependentHelperAudit.lean").read_text()
    assert not any(req[k] for k in ["official_checked","full_root_accepted","publication_ready","new_modules_kernel_checked","hosted_job_started"])
    assert req["template_scope"]["concrete_saved_CNF_equality_in_Lean"] is False
    checks["both_frozen_source_packets_prior_six_exact_bytes_and_all_66_reports"] = "PASS"
    data = read(P / "reference/instances-RENDERED-DATA-CHECK.json")
    tail = read(P / "reference/terminals-finite-readback.json")
    assert data["source_sha256"] == SOURCE_DIGESTS[0] and tail["source_sha256"] == SOURCE_DIGESTS[1]
    assert [data["templates"][f]["weighted_occurrences_per_side"] for f in ["area","axis"]] == [640,385]
    assert data["concrete_ordered_gate_digests_matched"] == 20 and data["concrete_gate_instances_compared"] == 988
    assert tail["rows_checked"] == 504 and tail["terminal_words_per_template"] == {"area":128,"axis":64}
    checks["recorded_finite_table_readbacks_match_actual_source_digests"] = "PASS"
    old_driver = (BASE / "run_hosted.py").read_text()
    new_driver = (P / "run_hosted.py").read_text()
    # Preserve execution and acceptance logic. Erase only the listed configuration
    # assignments and descriptive receipt strings, and compare the equivalent ASTs.
    def structure(text):
        tree = ast.parse(text)
        configurable = {"MODULE_HASHES","MODULE_IMPORTS","MODULE_SECONDS","PACKET_KIND",
                        "PACKET_REVISION","THEOREM_COUNT","NEW_THEOREM_COUNT","DEPENDENCY_THEOREM_COUNT"}
        for node in tree.body:
            if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in configurable:
                node.value = ast.Constant(None)
        for node in ast.walk(tree):
            if isinstance(node,ast.Dict):
                for i,key in enumerate(node.keys):
                    if isinstance(key,ast.Constant) and key.value=="limitations":
                        node.values[i]=ast.Constant(None)
            if isinstance(node,ast.Constant) and isinstance(node.value,str) and node.value.startswith(("Expected the isolated","Expected exactly ")):
                node.value="reviewed request diagnostic"
        return ast.dump(tree, include_attributes=False)
    assert structure(new_driver) == structure(old_driver)
    assert driver.ORIGINAL_MODULES == ["Geometry35","Sinz35","Encoding35"]
    assert driver.ALLOWED_AXIOMS == {"propext","Classical.choice","Quot.sound"}
    assert list(driver.MODULE_SECONDS.values()) == [480,480,480,120,300,300,300,300]
    assert (driver.COMPILE_SECONDS,driver.AUDIT_SECONDS,driver.RESERVE_BYTES)==(1500,180,512*1024*1024)
    assert (P/"run_hosted.sh").read_bytes()==(BASE/"run_hosted.sh").read_bytes()
    assert req["resource_policy"]=={"module_seconds":driver.MODULE_SECONDS,"source_seconds":1320,
        "audit_reserve_seconds":180,"absolute_compile_seconds":1500,"memory":"6g","cpus":2}
    old.compare_diff(P, BASE, "run_hosted.py", "runtime-changes.diff")
    checks["full_runtime_structure_offline_shell_caps_original_authentication_and_axiom_gate"] = "PASS"
    pub = req["publication"]
    base_workflow = (BASE/"replay.yml").read_text().replace(BASE.name,P.name).replace(
        "C3333 weighted ledger conservation","C3333 counter template arithmetic").replace(
        "c3333-counter-ledger","c3333-counter-templates")
    last = "      - "+pub["remote_packet"]+"/derived/CounterLedgerConservation35Review.lean\n"
    addition = "".join("      - "+pub["remote_packet"]+"/derived/"+m+".lean\n" for m in MODULES)
    assert replace_once(base_workflow, last, last+addition) == (P/"replay.yml").read_text()
    wf = yaml.load((P/"replay.yml").read_text(),Loader=yaml.BaseLoader)
    assert wf["name"]==pub["workflow_name"]=="C3333 counter template arithmetic"
    assert pub["workflow_path"]==".github/workflows/c3333-counter-templates.yml"
    assert wf["on"]["push"]["branches"]==[pub["branch"]] and wf["permissions"]=={"contents":"read"}
    assert wf["concurrency"]=={"group":"c3333-counter-templates-53e3f53c6189","cancel-in-progress":"false"}
    files=["run_hosted.py","run_hosted.sh","helper-request.json"]+[m["source"] for m in req["modules"]]+[
        "reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert wf["on"]["push"]["paths"]==[pub["workflow_path"]]+[pub["remote_packet"]+"/"+f for f in files]
    old.compare_diff(P,BASE,"replay.yml","workflow-changes.diff")
    checks["dedicated_owned_branch_workflow_14_paths_and_failure_receipt_emission"] = "PASS"
    return {"status":"STATIC_PASS_TEN_NEW_CLAIMS_UNCOMPILED","checks":checks,
        "manifest_checked":old.check_manifest(P) if check_seal else None,
        "required_modules":8,"required_reports":66,"dependency_reports":56,"new_reports":10,
        "request_sha256":sha(P/"helper-request.json"),"driver_sha256":sha(P/"run_hosted.py"),
        "workflow_sha256":sha(P/"replay.yml"),"kernel_checked":False,"official_checked":False,
        "full_root_accepted":False,"publication_ready":False}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-manifest",action="store_true")
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    content=json.dumps(verify(args.check_manifest),indent=2)+"\n"
    if args.output:
        args.output.write_text(content)
    print(content,end="")
