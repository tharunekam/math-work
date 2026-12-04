#!/usr/bin/env python3
"""Read-only mandatory gate for an observed full Weighted V3 acceptance receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ALLOWED={"propext","Classical.choice","Quot.sound"}


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def verify(packet,receipt,integrity,receipt_sha256,integrity_sha256):
    request=json.loads((packet/"helper-request.json").read_text())
    gate=request["weighted_v3_sealing_gate"]
    assert gate["status"]!="FAILED_ACTUAL_RESULT", "Parked after actual failure; new authorization and dependency evidence are required"
    prior=json.loads((packet/"reference/runtime-weighted-v3-helper-request.json").read_text())
    for value in [receipt_sha256,integrity_sha256]:assert re.fullmatch(r"[0-9a-f]{64}",value)
    assert sha(receipt)==receipt_sha256 and sha(integrity)==integrity_sha256
    r=json.loads(receipt.read_text());a=json.loads(integrity.read_text())
    assert r["packet_kind"]=="hosted_weighted_network" and r["packet_revision"]==3
    assert r["evidence_commit"]==gate["expected_evidence_commit"]=="14c3bb0c2165e2e320a59a52ae65af3c6d85ffa4"
    assert r["request_sha256"]==gate["expected_request_sha256"]==sha(packet/"reference/runtime-weighted-v3-helper-request.json")
    assert r["module_count"]==gate["required_module_count"]==6
    assert r["theorem_count"]==r["observed_axiom_report_count"]==gate["required_report_count"]==65
    assert r["helper_check_passed"] is True and r["kernel_compile_success"] is True
    assert r["axioms_allowed"] is True and r["pinned_inputs_verified"] is True and r["exit_code"]==0
    assert r["pins"]==prior["pins"]==request["pins"]
    assert r["diagnostic_audit_scope"]==gate["required_audit_scope"]=="all_modules"
    for key in ["missing_axiom_reports","duplicate_axiom_reports","audit_json_parse_error_lines","diagnostic_failed_modules","diagnostic_skipped_modules"]:assert r[key]==[]
    names=[m["name"] for m in prior["modules"]]
    declarations=[n for m in prior["modules"] for n in m["declarations"]]
    source_hashes={m["name"]:m["sha256"] for m in prior["modules"]}
    assert len(names)==6 and len(declarations)==len(set(declarations))==65
    assert r["source_sha256"]==source_hashes and source_hashes["WeightedNetwork35Review"]==gate["expected_weighted_source_sha256"]
    assert set(r["axioms"])==set(declarations) and all(set(value)<=ALLOWED for value in r["axioms"].values())
    assert r["diagnostic_compiled_modules"]==names
    ledger=r["compile_ledger"]
    assert ledger["all_modules_compiled"] is True and ledger["runtime_pins_verified"] is True and ledger["source_hashes_verified"] is True
    assert ledger["audit_scope"]=="all_modules" and ledger["audit_module_names"]==names and ledger["audit_theorem_names"]==declarations
    assert [row["module"] for row in ledger["modules"]]==names
    for row in ledger["modules"]:
        assert row["source_sha256"]==source_hashes[row["module"]]
        assert row["kernel_compile_success"] is True and row["exit_code"]==0 and row["stopped_for"] is None
        assert row["compiler_errors"]==row["json_parse_error_lines"]==[]
    audit=ledger["audit"]
    assert audit["module"]=="A214294IndependentHelperAudit" and audit["kernel_compile_success"] is True
    assert audit["exit_code"]==0 and audit["stopped_for"] is None and audit["compiler_errors"]==audit["json_parse_error_lines"]==[]
    assert a["integrity_passed"] is True and a["raw_receipt_sha256"]==receipt_sha256
    assert a["run_id"]==gate["expected_run_id"] and a["commit"]==r["evidence_commit"]
    assert a["hosted_helper_check_passed"] is True and a["audit_scope"]=="all_modules" and a["axiom_report_count"]==65
    for key in ["exact_console_receipt_matches_artifact","request_driver_shell_match_frozen_packet","compile_ledger_exactly_matches","all_source_and_stdout_stderr_hashes_match","all_successful_olean_hashes_match"]:assert a[key] is True
    assert r["official_checked"] is False and r["full_root_accepted"] is False and r["publication_ready"] is False
    return {"status":"OBSERVED_FULL_WEIGHTED_V3_GATE_VERIFIED","receipt_sha256":receipt_sha256,"receipt_bytes":receipt.stat().st_size,"integrity_sha256":integrity_sha256,"integrity_bytes":integrity.stat().st_size,"evidence_commit":r["evidence_commit"],"request_sha256":r["request_sha256"],"module_count":6,"report_count":65,"source_sha256":source_hashes,"scaffold_modified":False,"seal_or_launch_performed":False,"network_requests":0}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet",type=Path,default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--receipt",type=Path,required=True);ap.add_argument("--integrity",type=Path,required=True)
    ap.add_argument("--receipt-sha256",required=True);ap.add_argument("--integrity-sha256",required=True)
    args=ap.parse_args()
    print(json.dumps(verify(args.packet,args.receipt,args.integrity,args.receipt_sha256,args.integrity_sha256),indent=2))


if __name__=="__main__":main()
