#!/usr/bin/env python3
"""Check the new source's bindings to the actual q0_axis0 rows and accepted fold."""
import argparse
import hashlib
import importlib.util
from itertools import islice
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parent
Q0 = ROOT / "c3333-q0-axis0-soundness-v1"
FOLD = ROOT / "hosted-lean-cross-fold-v4"
SOURCE = PACKET / "Q0Axis0Extension35Review.lean"
INVENTORY = [
    "axis_allocation_certificate", "axis_extend_invariant", "axis_extend_input",
    "axis_units_of_value_twenty_five", "axis_auxiliary_extension",
]
NAMESPACE = "Packing35.Q0Axis0ExtensionReview."


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def literals(line):
    return [int(idx) * (1 if flag == "true" else -1)
            for idx, flag in re.findall(r"\((\d+), (true|false)\)", line)]


def run():
    provenance = read(PACKET / "source-provenance.json")
    for row in provenance["input_files"]:
        file = ROOT / row["path"]
        assert file.stat().st_size == row["bytes"] and digest(file) == row["sha256"]
    spec = importlib.util.spec_from_file_location("existing_fold_driver", FOLD / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    code = SOURCE.read_text()
    assert digest(SOURCE) == "740bbd867424bd21cdb355d145f63d8c56953007f17b85a57ab55abc431f7958"
    imports = re.findall(r"^import (\S+)$", code, re.M)
    assert imports == ["CrossFold35Review", "Q0Axis0Soundness35Review"]
    assert driver.source_policy(SOURCE)["declared_theorems"] == [NAMESPACE + name for name in INVENTORY]
    assert re.findall(r"^#print axioms (\w+)$", code, re.M) == INVENTORY
    assert not re.search(r"^set_option|^#eval", code, re.M)

    obs = ROOT / "bridge-observations/47297606184"
    receipt = read(obs / "recovered/research-helper-receipt.json")
    recovery = read(obs / "recovered/receipt-readback.json")
    integrity = read(obs / "artifact-integrity.json")
    assert receipt["helper_check_passed"] and receipt["diagnostic_audit_scope"] == "all_modules"
    assert (receipt["module_count"], receipt["observed_axiom_report_count"]) == (8,87)
    assert recovery["passed"] and len(recovery["gates"]) == 23 and all(recovery["gates"].values())
    assert integrity["integrity_passed"] and integrity["audit_scope"] == "all_modules"
    assert (integrity["run_id"], integrity["commit"]) == (47297606184,"ba9e679907b114a5ddcdc6fbcf357bf08185dc79")
    assert receipt["evidence_commit"] == integrity["commit"] == recovery["commit"]
    assert digest(obs / "recovered/research-helper-receipt.json") == recovery["receipt_sha256"] == integrity["raw_receipt_sha256"]
    fold = receipt["compile_ledger"]["modules"][-1]
    assert fold["module"] == imports[0] and fold["kernel_compile_success"]
    assert fold["source_sha256"] == digest(FOLD / "derived/CrossFold35Review.lean")
    assert set(receipt["axioms"]["Packing35.CrossFoldReview.extendGates_invariant"]) <= driver.ALLOWED_AXIOMS

    sound_obs = ROOT / "bridge-observations/47299422591"
    sound = read(sound_obs / "recovered/research-helper-receipt.json")
    sound_recovery = read(sound_obs / "recovered/receipt-readback.json")
    sound_integrity = read(sound_obs / "artifact-integrity.json")
    assert sound["helper_check_passed"] and sound["observed_axiom_report_count"] == 64
    assert sound["diagnostic_audit_scope"] == "all_modules" and sound["module_count"] == 6
    assert sound_recovery["passed"] and all(sound_recovery["gates"].values()) and len(sound_recovery["gates"]) == 23
    assert sound_integrity["integrity_passed"] and sound_integrity["raw_receipt_sha256"] == sound_recovery["receipt_sha256"]
    assert sound["source_sha256"][imports[1]] == digest(Q0 / "Q0Axis0Soundness35Review.lean")
    assert sound["evidence_commit"] == sound_integrity["commit"] == "024918ddebd1e5f9b6abd285f0a622624a5d4c7b"

    gates = [json.loads(line) for line in (Q0 / "selected-gates.jsonl").read_text().splitlines()]
    network = read(Q0 / "selected-network.json")
    qsrc = (Q0 / "Q0Axis0Soundness35Review.lean").read_text()
    imported_gates = re.findall(r"^  \.(half|full) ([^\n]+)", qsrc, re.M)
    assert len(imported_gates) == len(gates) == 46
    bound = 9408
    row_number = 62339
    for ordinal, ((kind, terms), gate) in enumerate(zip(imported_gates, gates, strict=True)):
        assert kind == gate["kind"] and gate["network_label"] == "q0_axis0" and gate["gate_index"] == 129 + ordinal
        assert literals(terms) == gate["inputs"] + [gate["sum_output"], gate["carry_output"]]
        assert max(abs(x) for x in gate["inputs"]) <= bound
        assert (gate["sum_output"], gate["carry_output"]) == (bound + 1, bound + 2)
        end = row_number + (14 if kind == "full" else 7) - 1
        assert gate["base_clause_rows_inclusive"] == [row_number, end]
        row_number = end + 1
        bound += 2
    assert bound == 9500 and row_number == 62962

    input_terms = qsrc.split("def q0Axis0InputSum",1)[1].split("def axisFrontier1",1)[0]
    boundary = literals(input_terms)
    assert boundary == network["initial_signed_literals"] and len(boundary) == 49
    assert len(set(map(abs, boundary))) == 43 and all(abs(v) <= 9408 for v in boundary)
    target_units = [9455,-9479,-9491,9497,9499,-9500]
    assert [u[0] for u in network["exact_units"]] == target_units
    assert network["output_bits_low_to_high"] == list(map(abs, target_units))
    assert sum(2**i for i,v in enumerate(target_units) if v > 0) == network["exact_target"] == 25
    expected = (Q0 / "q0-axis0-block.cnf").read_bytes().splitlines()
    assert expected[0] == b"p cnf 9500 629" and len(expected[1:]) == 629
    with (ROOT / "c3333-direct-rup-witnesses/base.cnf").open("rb") as stream:
        clauses = (line.rstrip() for line in stream if line.strip() and line[:1] not in (b"p",b"c"))
        assert list(islice(clauses, 62338, 62967)) == expected[1:]
    block = qsrc.split("def q0Axis0Formula",1)[1].split("theorem axis_formula_eq",1)[0]
    lean_rows = [literals(line) for line in block.splitlines() if line.lstrip().startswith("[(")]
    assert [[int(x) for x in line.split()[:-1]] for line in expected[1:]] == lean_rows
    assert lean_rows[-6:] == [[x] for x in target_units]
    assert "axisGates.length = 46 ∧ freshSequence 9408 axisGates = true" in code
    assert "extendGates 9408 axisGates assign" in code
    assert "rw [axis_formula_eq, CNF.eval_append, Bool.and_eq_true]" in code
    assert "q0Axis0Formula.eval (axisExtend assign) = true" in code
    return {"status":"STATIC_PASS", "source_sha256":digest(SOURCE), "theorems":[NAMESPACE+n for n in INVENTORY],
            "imports":imports, "accepted_fold_reports":87, "accepted_q0_soundness_reports":64, "fold_recovery_gates":23,
            "gate_count":46, "verified_output_interval":[9409,9500], "preserved_boundary":9408,
            "signed_input_occurrences":49, "distinct_input_variables":43,
            "saved_clause_interval":[62339,62967], "exact_clauses":629, "terminal_units":target_units,
            "target_value":25, "lean_executed":False, "source_kernel_checked":False,
            "source_status_at_preparation":"both imports accepted. Extension awaits hosted elaboration.",
            "official_checked":False, "full_root_accepted":False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--check-manifest",action="store_true")
    args = parser.parse_args()
    result = run()
    if args.check_manifest:
        index = read(PACKET / "MANIFEST.json")
        paths = {f.name for f in PACKET.iterdir() if f.is_file()}
        assert paths == {row["path"] for row in index["files"]} | {"MANIFEST.json"}
        for row in index["files"]:
            file = PACKET / row["path"]
            assert file.stat().st_size == row["bytes"] and digest(file) == row["sha256"]
        result["manifest_sha256"] = digest(PACKET / "MANIFEST.json")
    text = json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")
