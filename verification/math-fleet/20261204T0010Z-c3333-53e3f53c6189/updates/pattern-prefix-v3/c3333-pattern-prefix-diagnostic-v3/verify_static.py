#!/usr/bin/env python3
"""Reconstruct three exact V4 prefixes; no Lean, solver or network operations."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
FULL_SHA = "3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45"
RECEIPT_SHA = "bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871"
EXPECTED = {
    "F": ("7d5344b22b976ef0ec9a6cd6039bd5c8762bcc52fc4224792075d6b2f36aea0a", 22152, 827, 8, 8, 4),
    "G": ("44f4d5e5115adfa404bf68bf35dee526431ee620d5c15bac9af04d48bb69c887", 27035, 932, 13, 13, 8),
    "H": ("10d565835d3caf14ac13ea99a776069359216f95624f6403ef3edce865e588a0", 30207, 986, 17, 16, 11),
}


def digest(body):
    return hashlib.sha256(body).hexdigest()


def record(path):
    body = path.read_bytes()
    return {"path": path.relative_to(HERE).as_posix(), "bytes": len(body), "sha256": digest(body)}


def need(test, label):
    if not test:
        raise ValueError(label)


def events(raw):
    return {key: int(value) for key, value in (line.split() for line in raw.splitlines())}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    full_path = HERE / "reference/PatternNormalization35Review.v4.lean"
    original = full_path.read_bytes()
    need(digest(original) == FULL_SHA and len(original) == 36435, "exact full V4")
    parser = HERE / "reference/verify-static-v1.py"
    need(digest(parser.read_bytes()) == "e70b862ae4bbe12656cc0dc89c7204ec5ee060770cac4dbe477a52120f08f45c", "pinned lexical parser")
    strip = runpy.run_path(str(parser))["lean_code"]
    full_code = strip(original.decode())
    full_names = re.findall(r"^theorem\s+(\w+)", full_code, re.M)
    need(len(full_names) == 26, "full26 inventory retained")
    need(re.findall(r"^#print axioms\s+(\w+)", full_code, re.M) == full_names, "full26 explicit reports retained")
    construction = json.loads((HERE / "prefix-construction.json").read_text())
    need(construction["full_source_sha256"] == FULL_SHA and construction["full_source_bytes"] == 36435, "construction full-source binding")
    preamble = construction["common_preamble_utf8"].encode()
    need(preamble.startswith(b"/-\n") and not preamble.startswith(b"/-!"), "ordinary leading comment")
    need(digest(preamble) == construction["common_preamble_sha256"], "preamble pin")
    need([item["tag"] for item in construction["prefixes"]] == ["F", "G", "H"], "exact three prefixes")
    summaries = []
    for item in construction["prefixes"]:
        tag = item["tag"]
        expected_sha, cut, line, count, check_count, decide_count = EXPECTED[tag]
        names = full_names[:count]
        namespace = "Packing35.PatternPrefix" + tag + "Review"
        need(item["cut_end_byte_exclusive"] == cut and item["cut_through_line"] == line, "exact cut: " + tag)
        prefix = original[:cut]
        need(prefix.count(b"\n") == line and digest(prefix) == item["original_prefix_sha256"], "retained prefix pin")
        need(prefix.endswith(("#check " + names[-1] + "\n").encode()), "complete last command")
        old_ns = b"namespace Packing35.PatternNormalizationReview\n"
        new_ns = ("namespace " + namespace + "\n").encode()
        need(prefix.count(old_ns) == 1, "one namespace opening")
        need(item["namespace_rename"] == {"from": old_ns.decode(), "to": new_ns.decode(), "occurrences": 1}, "exact namespace rename")
        suffix = ("\n" + "".join("#print axioms " + name + "\n" for name in names)
                  + "\nend " + namespace + "\n").encode()
        need(item["appended_suffix_utf8"].encode() == suffix and digest(suffix) == item["appended_suffix_sha256"], "exact suffix")
        rebuilt = preamble + prefix.replace(old_ns, new_ns) + suffix
        path = HERE / item["source"]
        need(path.read_bytes() == rebuilt and digest(rebuilt) == expected_sha == item["source_sha256"]
             and len(rebuilt) == item["source_bytes"], "exact reconstructed source")
        code = strip(rebuilt.decode())
        need(re.findall(r"^import\s+(\S+)", code, re.M) == ["PhysicalSymmetry35Review"], "single unchanged import")
        need(re.findall(r"^namespace\s+(\S+)", code, re.M) == [namespace]
             and re.findall(r"^end\s+(\S+)", code, re.M) == [namespace], "one closed disjoint namespace")
        need(re.findall(r"^theorem\s+(\w+)", code, re.M) == names, "exact prefix theorem inventory")
        need(re.findall(r"^#print axioms\s+(\w+)", code, re.M) == names, "exact prefix report inventory")
        checks = re.findall(r"^#check\s+(\w+)", code, re.M)
        need(checks == re.findall(r"^#check\s+(\w+)", strip(prefix.decode()), re.M)
             and checks == item["progress_markers"] and len(checks) == check_count, "original progress markers retained")
        need(len(re.findall(r"\bdecide\s+\+kernel\b", code)) == decide_count, "retained decision-site count")
        need(re.findall(r"^set_option .+$", code, re.M) == re.findall(r"^set_option .+$", full_code, re.M), "unchanged source options")
        forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "opaque", "unsafe", "extern",
                     "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC"}
        need(not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code)) & forbidden, "no proof bypass")
        need(not re.search(r"#\s*eval\b|\+native\b", code), "no unchecked/native computation")
        summaries.append({"source": record(path), "namespace": namespace,
                          "claims": [namespace + "." + name for name in names], "reports": count,
                          "progress_markers": check_count, "kernel_decide_sites": decide_count})
    introduced = []
    previous_cut = EXPECTED["F"][1]
    for tag, expected_names in [
        ("G", ["representatives_card", "representatives_lower", "normalizeIndex_mem", "pattern_card", "pattern_bounds"]),
        ("H", ["pattern_inside", "pattern_transpose", "pattern_no_fixed", "representativeFlags_eq"]),
    ]:
        cut = EXPECTED[tag][1]
        delta = original[previous_cut:cut]
        need(re.findall(r"^theorem\s+(\w+)", strip(delta.decode()), re.M) == expected_names, "exact introduced theorem interval")
        introduced.append({"tag": tag, "bytes_added": len(delta), "claims_added": expected_names})
        previous_cut = cut
    receipt_path = HERE / "reference/failed-full-v6-receipt.json"
    need(digest(receipt_path.read_bytes()) == RECEIPT_SHA and receipt_path.stat().st_size == 55623, "genuine exact V6 failure receipt")
    receipt = json.loads(receipt_path.read_text())
    need(receipt["evidence_commit"] == "d560b54641fa42cf24e2a841edbb47b043f151b4", "actual evidence commit")
    need(receipt["kernel_compile_success"] is False and receipt["helper_check_passed"] is False
         and receipt["observed_axiom_report_count"] == 165 and receipt["theorem_count"] == 191, "failed full191-report scope")
    modules = receipt["compile_ledger"]["modules"]
    need(len(modules) == 12 and sum(entry["kernel_compile_success"] is True for entry in modules) == 11, "eleven actual passed dependencies")
    failed = next(entry for entry in modules if entry["module"] == "PatternNormalization35Review")
    need(failed["source_sha256"] == FULL_SHA and failed["exit_code"] == -9
         and failed["elapsed_seconds"] == 890.105164296 and failed["timeout_seconds"] == 900
         and failed["stopped_for"] is None and failed["compiler_errors"] == [], "actual full failure measurements")
    need(failed["stdout_sha256"] == digest(b"") == failed["stderr_sha256"], "actual empty-output hashes")
    before, after = events(failed["cgroup_memory_events_before"]), events(failed["cgroup_memory_events_after"])
    need(all(before[key] == 0 for key in ["max", "oom", "oom_kill"])
         and after["max"] == 44 and after["oom"] == after["oom_kill"] == 1, "actual OOM event increment")
    prior_path = HERE / "reference/prior-prefix-v2-receipt.json"
    need(digest(prior_path.read_bytes()) == "1fb935b2e54ef58c1c06aeab5892a6be0f512deb77eff2c0edbd4a6ea1f484f2", "prior diagnostic provenance")
    provenance = json.loads((HERE / "source-provenance.json").read_text())
    for pin in provenance["references"]:
        need(record(HERE / pin["path"]) == pin, "exact reference: " + pin["path"])
    for pin in provenance["protected_files"]:
        path = HERE.parent / pin["path"]
        need(path.stat().st_size == pin["bytes"] and digest(path.read_bytes()) == pin["sha256"], "unchanged frozen input: " + pin["path"])
    for path in HERE.rglob("*.json"):
        json.loads(path.read_text())
    for path in HERE.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    result = {"status": "EXACT_V4_PREFIX_STATIC_CHECKS_PASS_NOT_KERNEL_CHECKED", "prefixes": summaries,
              "full_source_sha256": FULL_SHA, "construction": record(HERE / "prefix-construction.json"),
              "introduced_intervals": introduced,
              "remaining_full_theorems_after_H": ["Packing35.PatternNormalizationReview." + name for name in full_names[17:]],
              "failed_full_run": 47274716696, "failed_receipt_sha256": RECEIPT_SHA,
              "observed_full_failure_seconds": failed["elapsed_seconds"],
              "cgroup_events_before": before, "cgroup_events_after": after,
              "internal_failure_boundary_known": False, "failure_location_inferred_from_runtime": False,
              "diagnostic_prefix_claims": 38, "intended_hosted_module_count": 5, "intended_hosted_report_count": 98,
              "per_prefix_cap_seconds": 180, "full_pattern_reports_still_required": 26, "full_bridge_reports_still_required": 191,
              "source_namespace_collision": False, "full_source_modified": False,
              "lean_executed": False, "kernel_checked": False, "official_checked": False,
              "full_root_accepted": False, "network_accessed": False, "job_launched": False,
              "runtime_caps_changed": False,
              "limitation": "Only real bounded prefix compilation can narrow the failure. Even all three successes leave nine later full-module theorems and full acceptance outstanding."}
    if args.write:
        (HERE / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    else:
        need(json.loads((HERE / "STATIC_REVIEW.json").read_text()) == result, "static receipt matches current sources")
    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        actual = [record(path) for path in sorted(HERE.rglob("*")) if path.is_file() and path.name != "MANIFEST.json"]
        need(actual == manifest["files"], "exact frozen manifest")
    print(json.dumps({key: result[key] for key in ["status", "prefixes", "diagnostic_prefix_claims", "kernel_checked"]}, indent=2))


if __name__ == "__main__":
    main()
