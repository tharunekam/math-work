#!/usr/bin/env python3
"""Verify the single candidate proof-body change, without running Lean."""
import argparse
import ast
import difflib
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OLD = "3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45"
NEW = "8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8"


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
    source = HERE / "PatternNormalization35Review.lean"
    old_path = HERE / "reference/PatternNormalization35Review.v4.lean"
    need(digest(source.read_bytes()) == NEW and digest(old_path.read_bytes()) == OLD, "exact old/new sources")
    old, new = old_path.read_text(), source.read_text()
    construction = json.loads((HERE / "repair-construction.json").read_text())
    rebuilt = old
    need(len(construction["edits"]) == 2, "one body change and one comment change")
    for edit in construction["edits"]:
        need(rebuilt.count(edit["old"]) == 1, "unique edit: " + edit["label"])
        rebuilt = rebuilt.replace(edit["old"], edit["new"], 1)
    need(rebuilt == new, "exact repair reconstruction")
    need((HERE / "source.diff").read_text() == "".join(difflib.unified_diff(
        old.splitlines(keepends=True), new.splitlines(keepends=True),
        fromfile="PatternNormalization35Review.v4.lean", tofile="PatternNormalization35Review.v5.lean")), "exact diff")
    parser = HERE / "reference/verify-static-v1.py"
    need(digest(parser.read_bytes()) == "e70b862ae4bbe12656cc0dc89c7204ec5ee060770cac4dbe477a52120f08f45c", "pinned parser")
    strip = runpy.run_path(str(parser))["lean_code"]
    before, after = strip(old), strip(new)
    old_decls, new_decls = declarations(before), declarations(after)
    need(list(old_decls) == list(new_decls), "complete declaration inventory unchanged")
    names = [name for name, d in old_decls.items() if d["kind"] == "theorem"]
    need(len(names) == 26, "all26 existing public claims retained")
    need(all(old_decls[name]["header"] == new_decls[name]["header"] for name in names), "all26 exact theorem statements")
    changed = [name for name in old_decls if old_decls[name] != new_decls[name]]
    need(changed == ["transposeRows_parity"], "only parity certificate body changed")
    definitions = [name for name, d in old_decls.items() if d["kind"] != "theorem"]
    need(all(old_decls[name] == new_decls[name] for name in definitions), "all literal data and definitions unchanged")
    reports = re.findall(r"^#print axioms (\w+)", after, re.M)
    need(reports == names == re.findall(r"^#print axioms (\w+)", before, re.M), "all26 ordered axiom reports retained")
    checks = re.findall(r"^#check (\w+)", after, re.M)
    need(checks == re.findall(r"^#check (\w+)", before, re.M) and len(checks) == 16, "all16 original progress markers")
    need(re.findall(r"^import .+$", after, re.M) == re.findall(r"^import .+$", before, re.M) == ["import PhysicalSymmetry35Review"], "unchanged import")
    need(re.findall(r"^set_option .+$", after, re.M) == re.findall(r"^set_option .+$", before, re.M), "unchanged options")
    need(len(re.findall(r"\bdecide\s+\+kernel\b", after)) == 11, "11 explicit kernel decisions retained")
    body = new_decls["transposeRows_parity"]["text"]
    need(body.count("decide +kernel") == 1 and "List.zipWith rowMatches (List.range 658) transposeRows.toList" in body,
         "one closed list certificate")
    need("Array.ext_getElem?" in body and "Array.getElem?_ofFn" in body
         and "Array.size_zipWith" in body and "transposeRows_size" in body, "symbolic extraction and length safeguards")
    forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "opaque", "unsafe", "extern",
                 "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC"}
    need(not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", after)) & forbidden, "no proof bypass")
    need(not re.search(r"#\s*eval\b|\+native\b", after), "no native or unchecked execution")
    api = json.loads((HERE / "API_REVIEW.json").read_text())
    api_path = HERE.parent / api["source"]["path"]
    need(digest(api_path.read_bytes()) == api["source"]["sha256"]
         == "d3d343ae6aec3ee4de41c7008e4391a923befa309428a5aea8681e6c47f32721", "cached pinned array source")
    lines = api_path.read_text().splitlines(keepends=True)
    for excerpt in api["excerpts"]:
        path = HERE / excerpt["path"]
        need(path.read_text() == "".join(lines[excerpt["first_line"] - 1:excerpt["last_line"]]), "exact API excerpt")
        need(path.stat().st_size == excerpt["bytes"] and digest(path.read_bytes()) == excerpt["sha256"], "excerpt pin")
    timeout_path = HERE / "reference/failed-prefix-v3-receipt.json"
    need(timeout_path.stat().st_size == 26039 and digest(timeout_path.read_bytes()) == "58e1ef6e840229680a3170dff9d51d8061a9ed06d789fbdc278c01ad685bd179", "actual timeout receipt")
    timeout = json.loads(timeout_path.read_text())
    need(timeout["kernel_compile_success"] is False and timeout["helper_check_passed"] is False
         and timeout["observed_axiom_report_count"] == 60, "actual failed diagnostic scope")
    timeouts = []
    for module in timeout["compile_ledger"]["modules"]:
        if module["module"].startswith("PatternPrefix"):
            need(module["exit_code"] == -15 and module["stopped_for"] == "module_timeout"
                 and module["timeout_seconds"] == 180 and module["compiler_errors"] == [], "actual timeout type/cap")
            need(module["stdout_sha256"] == digest(b"") == module["stderr_sha256"], "actual empty output")
            for key in ["cgroup_memory_events_before", "cgroup_memory_events_after"]:
                need(all(int(row.split()[1]) == 0 for row in module[key].splitlines()), "no diagnostic memory events")
            timeouts.append({"module": module["module"], "elapsed_seconds": module["elapsed_seconds"],
                             "stopped_for": module["stopped_for"]})
    need(len(timeouts) == 3, "three actual timed-out prefixes")
    full_failure_path = HERE / "reference/failed-full-v6-receipt.json"
    need(digest(full_failure_path.read_bytes()) == "bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871", "actual full failure pin")
    full_failure = json.loads(full_failure_path.read_text())
    pattern = next(m for m in full_failure["compile_ledger"]["modules"] if m["module"] == "PatternNormalization35Review")
    need(pattern["source_sha256"] == OLD and pattern["exit_code"] == -9
         and pattern["elapsed_seconds"] == 890.105164296, "actual full failure source")
    provenance = json.loads((HERE / "source-provenance.json").read_text())
    for pin in provenance["references"]:
        need(record(HERE / pin["path"]) == pin, "reference: " + pin["path"])
    for pin in provenance["protected_files"]:
        path = HERE.parent / pin["path"]
        need(path.stat().st_size == pin["bytes"] and digest(path.read_bytes()) == pin["sha256"], "frozen input: " + pin["path"])
    for path in HERE.rglob("*.json"):
        json.loads(path.read_text())
    for path in HERE.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    result = {"status": "EXACT_SINGLE_BODY_CANDIDATE_STATIC_PASS_NOT_KERNEL_CHECKED",
              "source": record(source), "prior_source_sha256": OLD,
              "theorems": ["Packing35.PatternNormalizationReview." + name for name in names],
              "theorem_count": 26, "axiom_report_count": 26, "additional_public_helpers": 0,
              "all26_statements_unchanged": True, "all_definitions_and_literal_data_unchanged": True,
              "all_other25_proof_bodies_unchanged": True, "changed_body": "transposeRows_parity",
              "imports_options_reports_markers_unchanged": True,
              "candidate_decision_target": "one List.zipWith Boolean list scan; no generated-array equality decision",
              "actual_prefix_timeouts": timeouts, "timeout_receipt_memory_events_all_zero": True,
              "internal_failure_boundary_known": False, "bottleneck_identified": False,
              "full_bridge_reports_still_required": 191, "bounded_certificate_comparison_required_first": True,
              "source_policy_changed": False, "runtime_limits_changed": False,
              "lean_executed": False, "kernel_checked": False, "resource_improvement_measured": False,
              "official_checked": False, "full_root_accepted": False}
    if args.write:
        (HERE / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    else:
        need(json.loads((HERE / "STATIC_REVIEW.json").read_text()) == result, "static receipt matches current source")
    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        actual = [record(path) for path in sorted(HERE.rglob("*")) if path.is_file() and path.name != "MANIFEST.json"]
        need(actual == manifest["files"], "exact frozen manifest")
    print(json.dumps({key: result[key] for key in ["status", "source", "theorem_count", "axiom_report_count", "changed_body", "kernel_checked"]}, indent=2))


if __name__ == "__main__":
    main()
