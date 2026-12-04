#!/usr/bin/env python3
"""Verify the generic ledger packet against the accepted Signed and Q0 packets."""
import argparse
import ast
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

import yaml

sys.dont_write_bytecode = True
PACKET = Path(__file__).resolve().parents[1]
ROOT = PACKET.parent
BASE = ROOT / "hosted-lean-q0-axis0-v1"
SIGNED = ROOT / "hosted-lean-signed-gates-v2"
SOURCE = ROOT / "c3333-counter-ledger-generic-v1"
GENERIC = "CounterLedgerConservation35Review"
SIGNED_MANIFEST = "be4cc17e6274a8dc6ead95eca248861fdb1878d9c6a8f436959709d0ef38e092"
Q0_MANIFEST = "837b06bd77c9da67051613f22d3dcea158750a1b4bb78e6aafd1d8f23c07cd7b"
SOURCE_MANIFEST = "cb8c32421a51e45e59943060c0a2a2357da7ab5074b525c35c05cf7da72dbae7"
GENERIC_SHA = "bf734c2fe75a34f69e81c0afff1e8129c7bf4ef65242a83411f228dbb77178de"
PUBLIC = ["gates_conserve", "incidence_conserves"]
QUALIFIED = ["Packing35.CounterLedgerConservationReview." + name for name in PUBLIC]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def replaced(text, changes):
    for before, after in changes.items():
        assert before in text, before
        text = text.replace(before, after)
    return text


def validate(check_seal=False):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    assert sha(BASE / "MANIFEST.json") == Q0_MANIFEST
    base_manifest = read(BASE / "MANIFEST.json")
    prior_checker = BASE / "review/static_check.py"
    record = next(row for row in base_manifest["files"] if row["path"] == "review/static_check.py")
    assert sha(prior_checker) == record["sha256"]
    old = load(prior_checker, "accepted_q0_packet_check")
    checks = {}
    for folder, expected in [(BASE, Q0_MANIFEST), (SIGNED, SIGNED_MANIFEST), (SOURCE, SOURCE_MANIFEST)]:
        old.check_manifest(folder, expected)
    for path in PACKET.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    for path in PACKET.rglob("*.json"):
        read(path)
    subprocess.run(["bash", "-n", str(PACKET / "run_hosted.sh")], check=True, timeout=10)
    checks["three_frozen_manifests_and_syntax"] = "PASS"
    refs = PACKET / "reference"
    for name, meta in read(PACKET / "source-provenance.json")["local_inputs"].items():
        copy = refs / name
        assert copy.read_bytes() == (ROOT / meta["workspace_path"]).read_bytes()
        assert sha(copy) == meta["sha256"] and copy.stat().st_size == meta["bytes"]
    signed = old.check_prior(refs, "signed-v2", SIGNED, 47267141299,
        "a78be2d1a88df4fb667b658f2b2dcf30b2e5360e",
        "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8",
        "f286a2c9dffbd248451e51afafbb0b31d8986b1f1d51de5c415e6977a8164212")
    q0 = old.check_prior(refs, "q0-v1", BASE, 47299422591,
        "024918ddebd1e5f9b6abd285f0a622624a5d4c7b",
        "2039c3df9d723d33723e1184b142521fa56d420cda19bd522fb31b645af5933c",
        "6612ccad1e358cbed0a9e2e7e612fa3542299b07b0c763d5a76ef2b86cc86767")
    checks["accepted_signed_54_and_runtime_basis_q0_64"] = "PASS"
    driver = load(PACKET / "run_hosted.py", "generic_ledger_driver")
    request = driver.request(PACKET)
    assert request["pins"] == signed["pins"] == q0["pins"] == driver.PINS
    modules = request["modules"]
    assert modules[:5] == q0["modules"][:5]
    assert [(m["name"], m["sha256"], m["declarations"]) for m in modules[:5]] == [
        (m["name"], m["sha256"], m["declarations"]) for m in signed["modules"]]
    for m in modules[:5]:
        assert (PACKET / m["source"]).read_bytes() == (SIGNED / m["source"]).read_bytes()
    assert [len(m["declarations"]) for m in modules] == [23, 7, 7, 6, 11, 2]
    assert (driver.THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT, driver.NEW_THEOREM_COUNT) == (56, 54, 2)
    m = modules[-1]
    assert m["name"] == GENERIC and m["declarations"] == QUALIFIED == read(SOURCE / "MANIFEST.json")["all_theorems"]
    assert m["imports"] == m["local_imports"] == ["SignedGateAssembly35Review"]
    file = PACKET / m["source"]
    assert sha(file) == m["sha256"] == GENERIC_SHA
    assert file.read_bytes() == (SOURCE / (GENERIC + ".lean")).read_bytes()
    assert re.findall(r"^#print axioms (\w+)$", file.read_text(), re.M) == PUBLIC
    assert len(re.findall(r"^private theorem ", file.read_text(), re.M)) == 4
    assert "#print axioms" in driver.audit_source(request)
    assert driver.audit_source(request) == (PACKET / "review/A214294IndependentHelperAudit.lean").read_text()
    assert not any(request[k] for k in ["official_checked", "full_root_accepted", "publication_ready", "new_modules_kernel_checked", "hosted_job_started"])
    assert request["generic_incidence"]["concrete_counter_application"] is False
    checks["six_exact_sources_and_56_ordered_public_reports"] = "PASS"
    cfg = read(PACKET / "review/runtime-config-delta.json")
    changes = cfg["driver_replacements"]
    assert changes == {"Q0Axis0Soundness35Review": GENERIC, q0["modules"][-1]["sha256"]: GENERIC_SHA,
        'PACKET_KIND = "hosted_q0_axis0"': 'PACKET_KIND = "hosted_counter_ledger"',
        "THEOREM_COUNT = 64": "THEOREM_COUNT = 56", "NEW_THEOREM_COUNT = 10": "NEW_THEOREM_COUNT = 2",
        "isolated q0_axis0 soundness v1 request": "isolated counter ledger v1 request",
        "exactly 64 distinct helper theorems": "exactly 56 distinct helper theorems"}
    base_driver = (BASE / "run_hosted.py").read_text()
    i = base_driver.index('"limitations": [') + len('"limitations": ')
    j = base_driver.index("]}", i) + 1
    expected = base_driver[:i] + json.dumps(cfg["receipt_limitations"], indent=4) + base_driver[j:]
    assert replaced(expected, changes) == (PACKET / "run_hosted.py").read_text()
    assert (PACKET / "run_hosted.sh").read_bytes() == (BASE / "run_hosted.sh").read_bytes()
    assert driver.ALLOWED_AXIOMS == {"Classical.choice", "propext", "Quot.sound"}
    assert driver.ORIGINAL_MODULES == ["Geometry35", "Sinz35", "Encoding35"]
    assert driver.MODULE_SECONDS == dict(zip([m["name"] for m in modules], [480,480,480,120,300,300], strict=True))
    assert (driver.COMPILE_SECONDS, driver.AUDIT_SECONDS, driver.RESERVE_BYTES) == (1500, 180, 512*1024*1024)
    assert request["resource_policy"] == {"module_seconds": driver.MODULE_SECONDS, "source_seconds":1320,
        "audit_reserve_seconds":180,"absolute_compile_seconds":1500,"memory":"6g","cpus":2}
    checks["accepted_driver_and_shell_preserved_except_exact_inventory_and_descriptions"] = "PASS"
    flow = cfg["workflow_replacements"]
    assert flow == {BASE.name: PACKET.name, "C3333 quadrant signed counter":"C3333 weighted ledger conservation",
        "c3333-q0-axis0":"c3333-counter-ledger", "Q0Axis0Soundness35Review":GENERIC}
    wf = (PACKET / "replay.yml").read_text()
    assert wf == replaced((BASE / "replay.yml").read_text(), flow)
    old.compare_diff(PACKET, BASE, "run_hosted.py", "runtime-changes.diff")
    old.compare_diff(PACKET, BASE, "replay.yml", "workflow-changes.diff")
    parsed = yaml.load(wf, Loader=yaml.BaseLoader)
    pub = request["publication"]
    assert parsed["name"] == pub["workflow_name"] == "C3333 weighted ledger conservation"
    assert pub["workflow_path"] == ".github/workflows/c3333-counter-ledger.yml"
    expected = ["run_hosted.py", "run_hosted.sh", "helper-request.json"] + [m["source"] for m in modules] + [
        "reference/pinned-statement.lean", "reference/lake-manifest.json"]
    assert parsed["on"]["push"]["paths"] == [pub["workflow_path"]] + [pub["remote_packet"]+"/"+f for f in expected]
    assert parsed["on"]["push"]["branches"] == [pub["branch"]]
    assert parsed["permissions"] == {"contents":"read"}
    assert parsed["concurrency"] == {"group":"c3333-counter-ledger-53e3f53c6189","cancel-in-progress":"false"}
    checks["dedicated_workflow_twelve_paths_and_full_fail_closed_finalizer"] = "PASS"
    return {"status":"STATIC_PASS_NEW_GENERIC_MODULE_UNCOMPILED","checks":checks,
        "manifest_checked":old.check_manifest(PACKET) if check_seal else None,
        "required_modules":6,"required_reports":56,"new_reports":2,"dependency_reports":54,
        "request_sha256":sha(PACKET/"helper-request.json"),"driver_sha256":sha(PACKET/"run_hosted.py"),
        "workflow_sha256":sha(PACKET/"replay.yml"),"kernel_checked":False,"official_checked":False,
        "full_root_accepted":False,"publication_ready":False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-manifest", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    out = json.dumps(validate(args.check_manifest), indent=2) + "\n"
    if args.output:
        args.output.write_text(out)
    print(out, end="")
