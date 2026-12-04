#!/usr/bin/env python3
"""Read-only exact observed Weighted V4 prerequisite; no source review substitutes."""
import argparse
import hashlib
import json
from pathlib import Path

ALLOWED={"propext","Classical.choice","Quot.sound"}
RAW="a0580f91db746a7ad565638ca8f3b6253ae4de337e60ce6e0d6acac22ff9d346"
RECOVERY="be0bbe34b2118b8a451203f850554fe8cbdbeb167eb4b6d6c938b600348f03dd"
INTEGRITY="c0864d13875109b7998979a319d4a6a13c2409d915875936ef4b0dc71ca25b64"


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def verify(packet):
    request=json.loads((packet/"helper-request.json").read_text());gate=request["weighted_v4_sealing_gate"]
    prior=json.loads((packet/"reference/accepted-weighted-v4-helper-request.json").read_text())
    raw=packet/"reference/accepted-weighted-v4-helper-receipt.json"
    recovery=packet/"reference/accepted-weighted-v4-recovery.json"
    integrity=packet/"reference/accepted-weighted-v4-artifact-integrity.json"
    assert sha(raw)==RAW and raw.stat().st_size==25112
    assert sha(recovery)==RECOVERY and recovery.stat().st_size==2839
    assert sha(integrity)==INTEGRITY and integrity.stat().st_size==11342
    r=json.loads(raw.read_text());back=json.loads(recovery.read_text());a=json.loads(integrity.read_text())
    assert gate["satisfied"] is True and gate["prefix_or_source_review_is_sufficient"] is False
    assert r["packet_kind"]=="hosted_weighted_network" and r["packet_revision"]==4
    assert r["evidence_commit"]==gate["expected_evidence_commit"]=="b2c408e5ef4042f0e3135652f20d542a3be5cf8b"
    assert r["request_sha256"]==gate["expected_request_sha256"]==sha(packet/"reference/accepted-weighted-v4-helper-request.json")=="db924b85faf95d7ae7f042bfd989663300e8f0ea81707d324a8d93569d717196"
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
    assert names==[m["name"] for m in request["modules"][:6]]
    assert len(names)==6 and len(declarations)==len(set(declarations))==65
    assert r["source_sha256"]==source_hashes=={m["name"]:m["sha256"] for m in request["modules"][:6]}
    assert source_hashes["WeightedNetwork35Review"]==gate["expected_weighted_source_sha256"]=="fa54ee2fdae0f1dd873ed71444dd7fd26ae4573cc3d3222b1b5fb96719f6e628"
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
    weighted=ledger["modules"][-1]
    assert weighted["elapsed_seconds"]==26.624213029000003
    for field in ["cgroup_memory_events_before","cgroup_memory_events_after"]:
        assert all(int(line.split()[1])==0 for line in weighted[field].splitlines())
    audit=ledger["audit"]
    assert audit["module"]=="A214294IndependentHelperAudit" and audit["kernel_compile_success"] is True
    assert audit["exit_code"]==0 and audit["stopped_for"] is None and audit["compiler_errors"]==audit["json_parse_error_lines"]==[]
    assert back["passed"] is True and back["failed_gates"]==[] and back["module_failures"]==[]
    assert len(back["gates"])==23 and all(value is True for value in back["gates"].values())
    assert back["run_id"]==gate["expected_run_id"]==47289533678 and back["job_id"]==gate["expected_job_id"]==144894318211
    assert back["commit"]==r["evidence_commit"] and back["receipt_sha256"]==RAW and back["receipt_bytes"]==25112
    assert back["observed_compiled_modules"]==names and back["axiom_reports"]==65 and back["finalizer_exit"]==0
    assert back["input_sha256"]["request"]==r["request_sha256"]
    identity=json.loads((packet/"reference/accepted-weighted-v4-expected-identity.json").read_text())
    assert back["expected_identity"]==identity and back["input_sha256"]["identity"]==sha(packet/"reference/accepted-weighted-v4-expected-identity.json")
    assert identity["run_id"]==47289533678 and identity["job_id"]==144894318211 and identity["audit_module"]=="A214294IndependentHelperAudit"
    assert a["integrity_passed"] is True and a["raw_receipt_sha256"]==RAW and a["raw_receipt_bytes"]==25112
    assert a["run_id"]==47289533678 and a["commit"]==r["evidence_commit"] and a["artifact_id"]==15819621712
    assert a["zip_bytes"]==5882670 and a["zip_sha256"]=="05f4e1fd4f65fcfb4f020f61e12049542e2c0eacb2865a35e48a8acae7d2ad5b"
    assert a["hosted_helper_check_passed"] is True and a["audit_scope"]=="all_modules" and a["axiom_report_count"]==65
    for key in ["exact_console_receipt_matches_artifact","request_driver_shell_match_frozen_packet","compile_ledger_exactly_matches","all_source_and_stdout_stderr_hashes_match","all_successful_olean_hashes_match"]:assert a[key] is True
    for record in [r,back,a]:
        assert record["official_checked"] is False and record["full_root_accepted"] is False and record["publication_ready"] is False
    return {"status":"OBSERVED_FULL_WEIGHTED_V4_GATE_VERIFIED","receipt_sha256":RAW,"receipt_bytes":25112,"recovery_sha256":RECOVERY,"all_recovery_gates_passed":23,"integrity_sha256":INTEGRITY,"run_id":47289533678,"job_id":144894318211,"evidence_commit":r["evidence_commit"],"request_sha256":r["request_sha256"],"module_count":6,"report_count":65,"source_sha256":source_hashes,"packet_modified":False,"seal_or_launch_performed":False,"network_requests":0}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--packet",type=Path,default=Path(__file__).resolve().parent.parent)
    args=ap.parse_args();print(json.dumps(verify(args.packet),indent=2))
