#!/usr/bin/env python3
"""Reconstruct isolated source slices and verify localization against genuine completed runs."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def read(path):
    return json.loads(path.read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check():
    manifest = read(HERE / "slice-construction.json")
    source = (ROOT / "hosted-lean-bridges-v8/derived/PatternNormalization35Review.lean").read_bytes()
    assert sha(source) == manifest["full_source_sha256"] == "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
    assert source == (ROOT / "c3333-pattern-normalization-review-v7/PatternNormalization35Review.lean").read_bytes()
    accepted = read(ROOT / "bridge-observations/47296906916/recovered/research-helper-receipt.json")
    base = (ROOT / "hosted-lean-pattern-symbolic-prefix-v2/derived/PatternPrefixLReview.lean").read_bytes()
    assert sha(base) == manifest["accepted_L8_source_sha256"] == accepted["source_sha256"]["PatternPrefixLReview"]
    assert accepted["helper_check_passed"] and accepted["diagnostic_audit_scope"] == "all_modules" and accepted["observed_axiom_report_count"] == 68
    root_prefix = "Packing35.PatternNormalizationReview."
    expected = [["pattern_bounds","pattern_inside"],["pattern_transpose"],["pattern_no_fixed"],["representativeFlags_eq"]]
    full_names = [n.decode() for n in re.findall(rb"^#print axioms (\w+)$",source,re.M)]
    assert [x for ns in expected for x in ns] == full_names[12:17]
    all_names = []
    for spec, names in zip(manifest["modules"], expected, strict=True):
        src = (HERE / spec["source"]).read_bytes()
        assert sha(src) == spec["source_sha256"] and len(src) == spec["source_bytes"]
        pieces = []
        for segment in spec["segments"]:
            start = source.index(segment["start_anchor"].encode())
            end = source.index(segment["end_anchor"].encode(), start)
            assert (start,end) == (segment["start_byte"],segment["end_byte_exclusive"])
            data = source[start:end]
            assert sha(data) == segment["sha256"] and len(data) == segment["bytes"]
            pieces.append(data)
        wrapper = spec["preamble_utf8"].encode()
        suffix = spec["suffix_utf8"].encode()
        assert src == wrapper + b"".join(pieces) + suffix
        ns = spec["namespace"]
        assert ns == "Packing35." + spec["module"]
        assert re.findall(r"^import (\S+)$", src.decode(), re.M) == ["PatternPrefixLReview"]
        assert re.findall(r"^namespace (\S+)$",src.decode(),re.M) == re.findall(r"^end (\S+)$",src.decode(),re.M) == [ns]
        assert re.findall(r"^set_option (.+)$",src.decode(),re.M) == re.findall(r"^set_option (.+)$",source.decode(),re.M)
        assert re.findall(r"^theorem (\w+)",src.decode(),re.M) == re.findall(r"^#print axioms (\w+)$",src.decode(),re.M) == names
        assert spec["report_names"] == [ns+"."+n for n in names]
        all_names.extend(spec["report_names"])
    assert len(set(all_names)) == 5 and set(all_names).isdisjoint(accepted["axioms"])
    flags = (HERE / "PatternFlagsSliceReview.lean").read_text()
    for declaration, first in [("representativeIndices",0),("representativeFlags",1151)]:
        literal = flags.split("def "+declaration+" :",1)[1].split(":= [",1)[1].split("]",1)[0]
        assert list(map(int,re.findall(r"\d+",literal))) == list(range(first,first+658,2))
    obs = ROOT / "bridge-observations/47299524934"
    raw = (obs / "recovered/research-helper-receipt.json").read_bytes()
    state = json.loads(raw)
    integrity = read(obs / "artifact-integrity.json")
    progress = read(HERE / "observed-progress.json")
    assert sha(raw) == progress["raw_receipt_sha256"] == integrity["raw_receipt_sha256"] == "e230711061973c2e2da6a110687f53b4fb8adf89d335e0c1dbd120d1d242f6e4"
    assert state["helper_check_passed"] is False and state["diagnostic_audit_scope"] == "successful_modules_only" and state["observed_axiom_report_count"] == 165
    assert integrity["integrity_passed"] and integrity["failed_modules"] == ["PatternNormalization35Review"]
    assert integrity["commit"] == state["evidence_commit"] == progress["commit"]
    row = state["compile_ledger"]["modules"][-1]
    assert row["source_sha256"] == sha(source) and row["exit_code"] == -9 and row["stopped_for"] is None and row["compiler_errors"] == []
    assert "oom_kill 0\n" in row["cgroup_memory_events_before"] and "oom_kill 1\n" in row["cgroup_memory_events_after"]
    proof_log = (HERE / "full-v8-pattern-stdout.partial.jsonl").read_bytes()
    assert sha(proof_log) == row["stdout_sha256"] == progress["member_sha256"] == "cd2640d6df9c4339429d8aaf5a30b1830790fa32fc58cf41aa5b6c4b1c151a71" and len(proof_log) == 4096
    lines = proof_log.splitlines()
    assert [json.loads(b)["data"].split()[0] for b in lines[:-1]] == [root_prefix+n for n in full_names[:11]]
    assert (root_prefix+"pattern_card").encode() in lines[-1] and b'"line":975' in lines[-1]
    try:
        json.loads(lines[-1])
    except json.JSONDecodeError:
        pass
    else:
        raise AssertionError("Expected the actual truncated final JSON record")
    return {"status":"STATIC_PASS","compiled_L8_diagnostic_reports":68,"new_diagnostic_reports":all_names,
            "required_total_modules":7,"required_total_reports":73,"full_pattern_required_reports":26,
            "full_bridge_required_reports":191,"full_pattern_reports_credited":0,"unchanged_caps_seconds":180,
            "fully_parsed_progress_markers":11,"truncated_next_marker":"pattern_card","exact_oom_command_identified":False,
            "lean_executed":False,"hosted_results_observed_for_slices":False,
            "official_checked":False,"full_root_accepted":False,"publication_ready":False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--check-manifest",action="store_true")
    args = parser.parse_args()
    output = check()
    if args.check_manifest:
        index = read(HERE / "MANIFEST.json")
        assert {p.name for p in HERE.iterdir() if p.is_file()} == {r["path"] for r in index["files"]} | {"MANIFEST.json"}
        for row in index["files"]:
            data = (HERE/row["path"]).read_bytes()
            assert len(data) == row["bytes"] and sha(data) == row["sha256"]
        output["manifest_sha256"] = sha((HERE/"MANIFEST.json").read_bytes())
    text = json.dumps(output,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")
