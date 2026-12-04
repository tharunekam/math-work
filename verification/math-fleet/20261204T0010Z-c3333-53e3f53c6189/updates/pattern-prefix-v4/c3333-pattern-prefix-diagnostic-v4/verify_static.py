#!/usr/bin/env python3
"""Verify the exact original/candidate certificate-prefix comparison."""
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
EXPECTED = {
    "I": {"role": "baseline_v4", "full": "3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45",
          "source": "d9f32242a337c2bfdc36ffe5f409e7358fe3e8964aeb6567c6daf9a29e151518", "cut": 20484, "line": 776, "bytes": 20970},
    "J": {"role": "candidate_v5", "full": "8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8",
          "source": "35fa5fd9b91e2b271cd78a5d6e1242f894609189530a5a8b28a14afabea798c8", "cut": 22867, "line": 821, "bytes": 23353},
}
CLAIMS = ["catalogRows_size", "transposeRows_size", "catalogIndex_bounded", "transposeRows_parity"]


def digest(body):
    return hashlib.sha256(body).hexdigest()


def record(path):
    body = path.read_bytes()
    return {"path": path.relative_to(HERE).as_posix(), "bytes": len(body), "sha256": digest(body)}


def need(test, label):
    if not test:
        raise ValueError(label)


def declarations(code):
    result = {}
    for match in re.finditer(r"^(def|abbrev|theorem)\s+(\w+)\b", code, re.M):
        nxt = re.search(r"^(?:def|abbrev|theorem|#|end)\b", code[match.end():], re.M)
        stop = match.end() + nxt.start() if nxt else len(code)
        text = code[match.start():stop].strip()
        result[match[2]] = {"kind": match[1], "header": text.partition(":=")[0].strip(), "text": text}
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    construction = json.loads((HERE / "prefix-construction.json").read_text())
    need(construction["kind"] == "exact_parity_certificate_prefix_comparison"
         and construction["comparison_revision"] == 1 and construction["diagnostic_revision"] == 4, "explicit comparison identity")
    need([entry["tag"] for entry in construction["prefixes"]] == ["I", "J"], "exact baseline/candidate pair")
    parser = HERE / "reference/verify-static-v1.py"
    need(digest(parser.read_bytes()) == "e70b862ae4bbe12656cc0dc89c7204ec5ee060770cac4dbe477a52120f08f45c", "pinned parser")
    strip = runpy.run_path(str(parser))["lean_code"]
    preamble = construction["common_preamble_utf8"].encode()
    need(preamble.startswith(b"/-\n") and not preamble.startswith(b"/-!"), "ordinary comparison comment")
    need(digest(preamble) == construction["common_preamble_sha256"], "exact comment pin")
    summaries, parsed, full_parsed = [], {}, {}
    for entry in construction["prefixes"]:
        tag = entry["tag"]
        expected = EXPECTED[tag]
        need(entry["role"] == entry["full_source_key"] == expected["role"], "explicit origin role")
        origin = construction["full_sources"][expected["role"]]
        original = (HERE / origin["path"]).read_bytes()
        need(digest(original) == origin["sha256"] == expected["full"] == entry["full_source_sha256"]
             and len(original) == origin["bytes"], "exact origin source")
        cut, line = expected["cut"], expected["line"]
        need(entry["cut_end_byte_exclusive"] == cut and entry["cut_through_line"] == line, "exact cut")
        prefix = original[:cut]
        need(prefix.count(b"\n") == line and prefix.endswith(b"#check transposeRows_parity\n")
             and digest(prefix) == entry["original_prefix_sha256"], "complete fourth-theorem boundary")
        namespace = "Packing35.PatternPrefix" + tag + "Review"
        old_ns = b"namespace Packing35.PatternNormalizationReview\n"
        new_ns = ("namespace " + namespace + "\n").encode()
        need(prefix.count(old_ns) == 1 and entry["namespace_rename"] == {
            "from": old_ns.decode(), "to": new_ns.decode(), "occurrences": 1}, "exact single namespace rename")
        suffix = ("\n" + "".join("#print axioms " + name + "\n" for name in CLAIMS)
                  + "\nend " + namespace + "\n").encode()
        need(entry["appended_suffix_utf8"].encode() == suffix and digest(suffix) == entry["appended_suffix_sha256"], "exact four-report closing suffix")
        rebuilt = preamble + prefix.replace(old_ns, new_ns) + suffix
        source = HERE / entry["source"]
        need(source.read_bytes() == rebuilt and digest(rebuilt) == expected["source"] == entry["source_sha256"]
             and len(rebuilt) == expected["bytes"] == entry["source_bytes"], "byte-exact prefix")
        code = strip(rebuilt.decode())
        need(re.findall(r"^import\s+(\S+)", code, re.M) == ["PhysicalSymmetry35Review"], "unchanged import")
        need(re.findall(r"^namespace\s+(\S+)", code, re.M) == [namespace]
             and re.findall(r"^end\s+(\S+)", code, re.M) == [namespace], "closed distinct namespace")
        need(re.findall(r"^theorem (\w+)", code, re.M) == CLAIMS
             and re.findall(r"^#print axioms (\w+)", code, re.M) == CLAIMS
             and re.findall(r"^#check (\w+)", code, re.M) == CLAIMS, "four exact claims/reports/markers")
        need(re.findall(r"^set_option .+$", code, re.M) == re.findall(r"^set_option .+$", strip(original.decode()), re.M), "unchanged source options")
        need(len(re.findall(r"\bdecide\s+\+kernel\b", code)) == 4, "four unchanged decision sites")
        forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "opaque", "unsafe", "extern",
                     "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC"}
        need(not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code)) & forbidden, "no bypass tokens")
        need(not re.search(r"#\s*eval\b|\+native\b", code), "no unchecked/native computation")
        parsed[tag], full_parsed[tag] = declarations(code), declarations(strip(original.decode()))
        summaries.append({"role": expected["role"], "source": record(source), "namespace": namespace,
                          "claims": [namespace + "." + name for name in CLAIMS], "reports": 4})
    need(list(parsed["I"]) == list(parsed["J"]), "same retained declaration inventory")
    need(all(parsed["I"][name]["header"] == parsed["J"][name]["header"] for name in CLAIMS), "same four public statements")
    changes = [name for name in parsed["I"] if parsed["I"][name] != parsed["J"][name]]
    need(changes == ["transposeRows_parity"], "only executable comparison difference is parity proof")
    need(list(full_parsed["I"]) == list(full_parsed["J"]), "full declaration inventory retained")
    full_names = [name for name, item in full_parsed["I"].items() if item["kind"] == "theorem"]
    need(len(full_names) == 26 and all(full_parsed["I"][name]["header"] == full_parsed["J"][name]["header"] for name in full_names), "all26 full statements retained")
    need([name for name in full_parsed["I"] if full_parsed["I"][name] != full_parsed["J"][name]] == ["transposeRows_parity"], "full source body-only change")
    candidate_body = parsed["J"]["transposeRows_parity"]["text"]
    need("List.zipWith rowMatches (List.range 658) transposeRows.toList" in candidate_body
         and "Array.ext_getElem?" in candidate_body, "candidate list certificate and symbolic extraction retained")
    timeout_path = HERE / "reference/failed-prefix-v3-receipt.json"
    need(digest(timeout_path.read_bytes()) == "58e1ef6e840229680a3170dff9d51d8061a9ed06d789fbdc278c01ad685bd179"
         and timeout_path.stat().st_size == 26039, "actual timeout receipt")
    timeout = json.loads(timeout_path.read_text())
    need(timeout["kernel_compile_success"] is False and timeout["helper_check_passed"] is False
         and timeout["observed_axiom_report_count"] == 60, "actual failed-prefix scope")
    failed_prefixes = [m for m in timeout["compile_ledger"]["modules"] if m["module"].startswith("PatternPrefix")]
    need(len(failed_prefixes) == 3, "three recorded prefix timeouts")
    for module in failed_prefixes:
        need(module["exit_code"] == -15 and module["stopped_for"] == "module_timeout"
             and module["timeout_seconds"] == 180 and module["compiler_errors"] == [], "timeout classification unchanged")
        for key in ["cgroup_memory_events_before", "cgroup_memory_events_after"]:
            need(all(int(row.split()[1]) == 0 for row in module[key].splitlines()), "no diagnostic OOM events")
    full_path = HERE / "reference/failed-full-v6-receipt.json"
    need(digest(full_path.read_bytes()) == "bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871", "actual full failure receipt")
    provenance = json.loads((HERE / "source-provenance.json").read_text())
    for pin in provenance["references"]:
        need(record(HERE / pin["path"]) == pin, "exact reference: " + pin["path"])
    for pin in provenance["protected_files"]:
        path = HERE.parent / pin["path"]
        need(path.stat().st_size == pin["bytes"] and digest(path.read_bytes()) == pin["sha256"], "unchanged protected file: " + pin["path"])
    for path in HERE.rglob("*.json"):
        json.loads(path.read_text())
    for path in HERE.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    result = {"status": "PAIRED_CERTIFICATE_PREFIX_STATIC_PASS_NOT_KERNEL_CHECKED", "prefixes": summaries,
              "construction": record(HERE / "prefix-construction.json"),
              "same_four_statements": True, "same_retained_definitions_literal_data_first_three_proofs": True,
              "only_executable_comparison_difference": "transposeRows_parity proof body",
              "all26_full_statements_still_required": True, "full_bridge_reports_still_required": 191,
              "intended_hosted_modules": 4, "intended_hosted_reports": 68, "per_prefix_cap_seconds": 180,
              "actual_prior_prefix_stop_reason": "module_timeout", "actual_prior_prefix_memory_events_all_zero": True,
              "internal_failure_boundary_known": False, "bottleneck_identified": False,
              "baseline_result_assumed": False, "candidate_result_assumed": False,
              "full_sources_modified": False, "runtime_caps_changed": False, "source_policy_changed": False,
              "lean_executed": False, "kernel_checked": False, "network_accessed": False,
              "resource_improvement_measured": False, "official_checked": False, "full_root_accepted": False}
    if args.write:
        (HERE / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    else:
        need(json.loads((HERE / "STATIC_REVIEW.json").read_text()) == result, "static receipt matches current source")
    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        need(manifest["files"] == [record(path) for path in sorted(HERE.rglob("*")) if path.is_file() and path.name != "MANIFEST.json"], "exact frozen manifest")
    print(json.dumps({key: result[key] for key in ["status", "prefixes", "intended_hosted_reports", "kernel_checked"]}, indent=2))


if __name__ == "__main__":
    main()
