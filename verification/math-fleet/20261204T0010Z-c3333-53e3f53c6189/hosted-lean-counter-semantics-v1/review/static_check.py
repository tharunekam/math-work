#!/usr/bin/env python3
"""Check the block and family sources against the accepted 8/66 template request."""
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
P = Path(__file__).resolve().parents[1]
W = P.parent
BASE = W / "hosted-lean-counter-templates-v1"
Q0 = W / "hosted-lean-q0-axis0-v1"
BASE_MF = "cd42b4c07251662abd3ddca2cd70a65153e7bc7596cf86e949f18d2341d37f7a"
Q0_MF = "837b06bd77c9da67051613f22d3dcea158750a1b4bb78e6aafd1d8f23c07cd7b"
MODULES = ["CounterBlockSemantics35Review", "CounterFamilyComposition35Review"]
SOURCE_FILES = ["c3333-counter-block-semantics-v1", "c3333-counter-composition-v1"]
SOURCE_DIGESTS = [
    "e19b2ecd8cedd88705ebd496d44823dc47fa5ff31f45a15ddc265acc3bfd7aa5",
    "719a90f61fbaf3ee091802666765c263e922e691b9f0b198212e3ea4c83ab104",
]
SOURCE_PINS = ["e1c1811bd9b2445171bfec82259fcf204192c648a1209218dd6af21be4e66319",
               "b429f0719ccecdaac0cf4613cfe4b29e7455afecd0795853c07febe741c5c0ae"]
NAMES = [["area_word","area_block_iff","axis_word","axis_block_iff"], ["extendFamily_correct"]]
NAMESPACES = ["Packing35.CounterBlockSemanticsReview.", "Packing35.CounterFamilyCompositionReview."]
IMPORTS = [["CounterTemplateInstances35Review","CounterTerminals35Review"], ["SignedGateAssembly35Review"]]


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
    signed = old.check_prior(P / "reference", "templates-v1", BASE, 47304161629,
        "e75015356fee368b1ab5fd474b97ac9a81eadd8b",
        "83be5ede019f163d33d2c886ac984d0e5319d69a4881d17490f48d36f07a7628",
        "c5221047faa8ac806054a82f098046b48344730a4aad9ba22ff31a665f3632c6")
    assert len(signed["modules"]) == 8 and sum(len(m["declarations"]) for m in signed["modules"]) == 66
    ref = P / "reference"
    old_raw = read(ref / "templates-v1-receipt.json")
    old_int = read(ref / "templates-v1-integrity.json")
    recovered = read(ref / "templates-v1-recovery.json")
    assert (prior["run_id"],prior["job_id"]) == (recovered["run_id"],recovered["job_id"]) == (47304161629,144942818070)
    assert prior["artifact_sha256"] == old_int["zip_sha256"] == "cadb2138bc9217bea5636292b273872da9edf27e348d5effdff682e1ef771b35"
    assert prior["artifact_id"] == old_int["artifact_id"] == 15824968161 and prior["artifact_bytes"] == old_int["zip_bytes"] == 1682384
    assert prior["receipt_sha256"] == old_int["raw_receipt_sha256"]
    assert prior["artifact_integrity_sha256"] == sha(ref / "templates-v1-integrity.json")
    assert prior["recovery_sha256"] == sha(ref / "templates-v1-recovery.json")
    assert prior["request_sha256"] == sha(ref / "templates-v1-request.json")
    assert old_raw["compile_ledger"]["audit_theorem_names"] == [n for m in signed["modules"] for n in m["declarations"]]
    checks["accepted_templates_8_66_exact_source_ledger_artifact_and_23_recovery_gates"] = "PASS"
    driver = load(P / "run_hosted.py", "combined_template_driver")
    assert driver.request(P) == req
    assert req["pins"] == signed["pins"] == driver.PINS
    assert req["modules"][:8] == signed["modules"]
    assert [len(m["declarations"]) for m in req["modules"]] == [23,7,7,6,11,2,6,4,4,1]
    for m in req["modules"][:8]:
        assert (P / m["source"]).read_bytes() == (BASE / m["source"]).read_bytes()
        assert sha(P / m["source"]) == old_raw["source_sha256"][m["name"]]
    for j, m in enumerate(req["modules"][8:]):
        folder = W / SOURCE_FILES[j]
        manifest_pin = req["source_manifest_sha256"][SOURCE_FILES[j]]
        assert manifest_pin == SOURCE_PINS[j]
        old.check_manifest(folder, manifest_pin)
        assert m["name"] == MODULES[j] and m["sha256"] == SOURCE_DIGESTS[j]
        assert m["local_review_manifest_sha256"] == manifest_pin
        assert m["independent_source_review_sha256"] == sha(folder / "SOURCE-REVIEW.json")
        assert (P / m["source"]).read_bytes() == (folder / (m["name"]+".lean")).read_bytes()
        assert m["imports"] == m["local_imports"] == IMPORTS[j]
        assert m["declarations"] == [NAMESPACES[j]+s for s in NAMES[j]]
        assert re.findall(r"^#print axioms (\S+)$", (P/m["source"]).read_text(), re.M) == NAMES[j]
    assert req["packet_kind"] == "hosted_counter_block_semantics" and req["packet_revision"] == 1
    assert (driver.THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT, driver.NEW_THEOREM_COUNT) == (71,66,5)
    assert driver.audit_source(req) == (P / "review/A214294IndependentHelperAudit.lean").read_text()
    assert not any(req[k] for k in ["official_checked","full_root_accepted","publication_ready","new_modules_kernel_checked","hosted_job_started"])
    scope = req["counter_scope"]
    assert scope["generated_block_equivalence_templates"] == ["area","axis"]
    assert scope["equivalence_requires_gate_satisfaction_on_fixed_assignment"] is True
    assert scope["abstract_family_composition_requires_block_extensions_and_support"] is True
    assert (scope["concrete_saved_CNF_equalities"],scope["concrete_lean_family_instances"]) == (0,0)
    wire = read(W / SOURCE_FILES[0] / "WIRE-READBACK.json")
    assert wire["source_sha256"] == SOURCE_DIGESTS[0]
    for label, ids in [("area",[127,159,175,183,187,189,190]), ("axis",[96,120,132,138,140,141])]:
        assert wire["terminal_wire_and_weight"][label] == [[v,2**i] for i,v in enumerate(ids)]
    allocation = read(W / SOURCE_FILES[1] / "FINITE-ALLOCATION.json")
    assert allocation["concrete_lean_block_instances"] == 0
    assert [(x["before"],x["after"]) for x in allocation["slots"]] == list(zip(
        [9282] + [x["after"] for x in allocation["slots"][:-1]], [x["after"] for x in allocation["slots"]]))
    assert len(allocation["slots"]) == 20 and allocation["slots"][-1]["after"] == 11258
    checks["frozen_new_sources_and_71_declarations_ordinal_weights_and_conditional_family_scope"] = "PASS"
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
    assert list(driver.MODULE_SECONDS.values()) == [480,480,480,120,300,300,300,300,300,300]
    assert (driver.COMPILE_SECONDS,driver.AUDIT_SECONDS,driver.RESERVE_BYTES)==(1500,180,512*1024*1024)
    assert (P/"run_hosted.sh").read_bytes()==(BASE/"run_hosted.sh").read_bytes()
    assert req["resource_policy"]=={"module_seconds":driver.MODULE_SECONDS,"source_seconds":1320,
        "audit_reserve_seconds":180,"absolute_compile_seconds":1500,"memory":"6g","cpus":2}
    old.compare_diff(P, BASE, "run_hosted.py", "runtime-changes.diff")
    checks["full_runtime_structure_offline_shell_caps_original_authentication_and_axiom_gate"] = "PASS"
    pub = req["publication"]
    base_workflow = (BASE/"replay.yml").read_text().replace(BASE.name,P.name).replace(
        "C3333 counter template arithmetic","C3333 counter block semantics").replace(
        "c3333-counter-templates","c3333-counter-semantics")
    last = "      - "+pub["remote_packet"]+"/derived/CounterTerminals35Review.lean\n"
    addition = "".join("      - "+pub["remote_packet"]+"/derived/"+m+".lean\n" for m in MODULES)
    assert replace_once(base_workflow, last, last+addition) == (P/"replay.yml").read_text()
    wf = yaml.load((P/"replay.yml").read_text(),Loader=yaml.BaseLoader)
    assert wf["name"]==pub["workflow_name"]=="C3333 counter block semantics"
    assert pub["workflow_path"]==".github/workflows/c3333-counter-semantics.yml"
    assert wf["on"]["push"]["branches"]==[pub["branch"]] and wf["permissions"]=={"contents":"read"}
    assert wf["concurrency"]=={"group":"c3333-counter-semantics-53e3f53c6189","cancel-in-progress":"false"}
    files=["run_hosted.py","run_hosted.sh","helper-request.json"]+[m["source"] for m in req["modules"]]+[
        "reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert wf["on"]["push"]["paths"]==[pub["workflow_path"]]+[pub["remote_packet"]+"/"+f for f in files]
    old.compare_diff(P,BASE,"replay.yml","workflow-changes.diff")
    checks["dedicated_owned_branch_workflow_16_paths_and_failure_receipt_emission"] = "PASS"
    return {"status":"STATIC_PASS_FIVE_NEW_CLAIMS_UNCOMPILED","checks":checks,
        "manifest_checked":old.check_manifest(P) if check_seal else None,
        "required_modules":10,"required_reports":71,"dependency_reports":66,"new_reports":5,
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
