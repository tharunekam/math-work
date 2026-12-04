#!/usr/bin/env python3
"""Verify the exact full Pattern parity repair; never run Lean or a solver."""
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
OLD = "43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162"
NEW = "3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45"
RECEIPT = "1fb935b2e54ef58c1c06aeab5892a6be0f512deb77eff2c0edbd4a6ea1f484f2"
PREFIX = "Packing35.PatternNormalizationReview."


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest(path.read_bytes())


def record(path):
    data = path.read_bytes()
    return {"path": path.relative_to(HERE).as_posix(), "bytes": len(data), "sha256": digest(data)}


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


def memory_events(raw):
    return {key: int(value) for key, value in (line.split() for line in raw.splitlines())}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    source = HERE / "PatternNormalization35Review.lean"
    old_path = HERE / "reference/PatternNormalization35Review.v3.lean"
    need(sha(source) == NEW and sha(old_path) == OLD, "exact old/new hashes")
    old, new = old_path.read_text(), source.read_text()
    construction = json.loads((HERE / "repair-construction.json").read_text())
    reconstructed = old
    need(len(construction["edits"]) == 4, "four exact edit groups")
    for edit in construction["edits"]:
        need(reconstructed.count(edit["old"]) == 1, "unique edit: " + edit["label"])
        reconstructed = reconstructed.replace(edit["old"], edit["new"], 1)
    need(reconstructed == new, "exact repair reconstruction")
    expected_diff = "".join(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True),
                                               fromfile="PatternNormalization35Review.v3.lean",
                                               tofile="PatternNormalization35Review.v4.lean"))
    need((HERE / "source.diff").read_text() == expected_diff, "exact complete diff")
    parser = HERE / "reference/verify-static-v1.py"
    need(sha(parser) == "e70b862ae4bbe12656cc0dc89c7204ec5ee060770cac4dbe477a52120f08f45c", "pinned lexical parser")
    strip = runpy.run_path(str(parser))["lean_code"]
    before, after = strip(old), strip(new)
    old_decls, new_decls = declarations(before), declarations(after)
    old_names = [name for name, d in old_decls.items() if d["kind"] == "theorem"]
    new_names = [name for name, d in new_decls.items() if d["kind"] == "theorem"]
    helpers = ["transposeRows_parity", "transposeRaw_parity"]
    need(len(old_names) == 24 and len(new_names) == 26, "24 old and 26 new theorem declarations")
    need([name for name in new_names if name not in helpers] == old_names, "all old theorem names and order retained")
    need([name for name in new_decls if name not in old_decls] == helpers, "exactly two new declarations")
    need(all(new_decls[name]["header"] == old_decls[name]["header"] for name in old_names), "all24 original headers exact")
    definitions = [name for name, d in old_decls.items() if d["kind"] != "theorem"]
    need(all(new_decls[name] == old_decls[name] for name in definitions), "all original definitions/data exact")
    changed = [name for name in old_names if new_decls[name]["text"] != old_decls[name]["text"]]
    need(changed == ["transposeRaw_bounded", "transposeIndex_involutive", "transposeIndex_no_fixed", "representatives_lower"],
         "only the four specified original proof bodies changed")
    candidate = HERE / "reference/TransposeParityCandidate.lean"
    need(sha(candidate) == "03de8bf9eb0ef23b85a91923542e4e7504e022f68e578b1776fc7a7015613d74", "reviewed candidate source exact")
    candidate_decls = declarations(strip(candidate.read_text()))
    for name in helpers + changed[:3] + ["transposeIndex"]:
        need(new_decls[name] == candidate_decls[name], "exact reviewed candidate declaration: " + name)
    reports = re.findall(r"^#print axioms\s+(\w+)", after, re.M)
    need(reports == new_names, "all26 explicit reports in declaration order")
    need([name for name in reports if name not in helpers] == re.findall(r"^#print axioms\s+(\w+)", before, re.M),
         "all24 old axiom reports retained")
    checks = re.findall(r"^#check\s+(\w+)", after, re.M)
    need(len(checks) == 16 and [name for name in checks if name not in helpers] == re.findall(r"^#check\s+(\w+)", before, re.M),
         "all14 original progress markers plus two helpers")
    need(re.findall(r"^import .+$", after, re.M) == ["import PhysicalSymmetry35Review"], "unchanged single import")
    need(re.findall(r"^set_option .+$", after, re.M) == re.findall(r"^set_option .+$", before, re.M), "unchanged options")
    need(len(re.findall(r"\bdecide\s+\+kernel\b", after)) == 11, "11 remaining explicit kernel decisions")
    forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "opaque", "unsafe", "extern",
                 "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC"}
    need(not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", after)) & forbidden, "no prohibited proof bypass tokens")
    need(not re.search(r"#\s*eval\b|\+native\b", after), "no native/unchecked computation")
    table = re.search(r"^def transposeRows : Array ℕ := #\[([\s\S]*?)^\]", new, re.M)
    need(table is not None, "saved transpose array present")
    values = [int(s) for s in re.findall(r"\d+", table[1])]
    need(values == [i + 1 if i % 2 == 0 else i - 1 for i in range(658)], "exact adjacent-swap data")
    receipt_path = HERE / "reference/failed-prefix-v2-receipt.json"
    need(sha(receipt_path) == RECEIPT and receipt_path.stat().st_size == 25225, "genuine receipt exact")
    receipt = json.loads(receipt_path.read_text())
    need(receipt["evidence_commit"] == "6aef4870d16b302016dbd51dbb19d425e656411f", "actual evidence commit")
    need(receipt["kernel_compile_success"] is False and receipt["helper_check_passed"] is False
         and receipt["observed_axiom_report_count"] == 64, "failed diagnostic with64 observed reports")
    modules = {entry["module"]: entry for entry in receipt["compile_ledger"]["modules"]}
    prefixes = json.loads((HERE / "reference/prefix-v2-construction.json").read_text())
    old_bytes = old.encode()
    prefix_observations = []
    for entry in prefixes["prefixes"]:
        prefix_bytes = old_bytes[:entry["cut_end_byte_exclusive"]]
        need(digest(prefix_bytes) == entry["original_prefix_sha256"], "retained prefix bytes: " + entry["tag"])
        rename = entry["namespace_rename"]
        retained = prefix_bytes.decode()
        need(retained.count(rename["from"]) == 1, "one namespace rename")
        built = prefixes["common_preamble_utf8"] + retained.replace(rename["from"], rename["to"], 1) + entry["appended_suffix_utf8"]
        need(digest(built.encode()) == entry["source_sha256"] and len(built.encode()) == entry["source_bytes"], "exact diagnostic source")
        actual = modules[entry["module"]]
        need(actual["source_sha256"] == entry["source_sha256"], "actual receipt/source binding")
        events_before = memory_events(actual["cgroup_memory_events_before"])
        events_after = memory_events(actual["cgroup_memory_events_after"])
        delta = {key: events_after[key] - events_before[key] for key in events_before}
        need(actual["timeout_seconds"] == 180 and actual["stopped_for"] is None and actual["compiler_errors"] == [], "actual diagnostic controls")
        if entry["tag"] == "C":
            need(actual["exit_code"] == 0 and actual["kernel_compile_success"] is True
                 and all(value == 0 for value in delta.values()), "C passed without memory events")
        else:
            need(actual["exit_code"] == -9 and actual["kernel_compile_success"] is False
                 and delta["oom"] == 1 and delta["oom_kill"] == 1, "D/E independent OOM increments")
        prefix_observations.append({"module": entry["module"], "exit_code": actual["exit_code"],
                                    "elapsed_seconds": actual["elapsed_seconds"], "memory_event_delta": delta})
    c, d = prefixes["prefixes"][:2]
    boundary = strip(old_bytes[c["cut_end_byte_exclusive"]:d["cut_end_byte_exclusive"]].decode())
    need(re.findall(r"^theorem (\w+)", boundary, re.M) == ["transposeIndex_involutive"]
         and re.findall(r"^def (\w+)", boundary, re.M) == ["transposeIndex"], "exact C/D failure boundary")
    inventory = json.loads((HERE / "theorem-inventory.json").read_text())
    need(inventory["all_theorems"] == [PREFIX + name for name in new_names], "exact inventory")
    need(inventory["retained_original_theorems"] == [PREFIX + name for name in old_names], "retained inventory")
    need(inventory["new_helper_theorems"] == [PREFIX + name for name in helpers], "helper inventory")
    provenance = json.loads((HERE / "source-provenance.json").read_text())
    for pin in provenance["references"]:
        need(record(HERE / pin["path"]) == pin, "reference pin: " + pin["path"])
    for pin in provenance["protected_files"]:
        protected = HERE.parent / pin["path"]
        need(protected.stat().st_size == pin["bytes"] and sha(protected) == pin["sha256"], "frozen file unchanged: " + pin["path"])
    for path in HERE.rglob("*.json"):
        json.loads(path.read_text())
    for path in HERE.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    result = {"status": "STATIC_PARITY_REPAIR_PASS_V4_UNCOMPILED", "source": record(source),
              "prior_source_sha256": OLD, "theorem_count": 26, "axiom_report_count": 26,
              "retained_original_theorem_count": 24, "new_helper_theorems": [PREFIX + name for name in helpers],
              "all_24_original_statements_unchanged": True, "all_original_definitions_and_data_unchanged": True,
              "changed_original_proof_bodies": changed, "all_other_original_proof_bodies_unchanged": True,
              "old_axiom_reports_retained": True, "remaining_kernel_decide_sites": 11,
              "progress_markers": 16, "unchanged_definitions": definitions,
              "failed_prefix_run": 47272520641, "failed_receipt_sha256": RECEIPT,
              "prefix_observations": prefix_observations, "failure_boundary": "C to D: transposeIndex_involutive",
              "intended_full_bridge_modules": 12, "intended_full_bridge_reports": 191,
              "runtime_limits_changed": False, "source_policy_changed": False,
              "lean_executed": False, "kernel_checked": False, "performance_measured": False,
              "official_checked": False, "full_root_accepted": False,
              "limitation": "Actual bounded Lean must check all26 statements and determine the resource cost of the closed certificate and remaining finite proofs."}
    if args.write:
        (HERE / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    else:
        need(json.loads((HERE / "STATIC_REVIEW.json").read_text()) == result, "static receipt matches current check")
    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        actual_files = [record(path) for path in sorted(HERE.rglob("*")) if path.is_file() and path.name != "MANIFEST.json"]
        need(manifest["files"] == actual_files, "frozen manifest exact")
    print(json.dumps({key: result[key] for key in ["status", "source", "theorem_count", "axiom_report_count", "changed_original_proof_bodies", "kernel_checked"]}, indent=2))


if __name__ == "__main__":
    main()
