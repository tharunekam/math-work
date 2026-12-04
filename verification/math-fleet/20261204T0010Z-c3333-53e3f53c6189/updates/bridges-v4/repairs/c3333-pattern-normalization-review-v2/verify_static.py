#!/usr/bin/env python3
"""Read-only checks for the isolated Pattern V2 proof-cost repair; never run Lean."""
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
MODULE = "PatternNormalization35Review"
EXPECTED_OLD = "77beb8a805c47507feca3406d9f44eb4b410ca3bedf0403fb9218cad710652ae"
EXPECTED_NEW = "edecf966208d136bc33127c89062fd1e220c63fcc13d9ab2012b13e0326ad8b9"
CHANGED = ["representatives_card", "representatives_lower", "normalizeIndex_mem"]
DIAGNOSTICS = ["catalogRows_size", "transposeRows_size", "catalogIndex_bounded",
    "transposeRaw_bounded", "transposeIndex_involutive", "transposeIndex_no_fixed",
    "representatives_card", "representatives_lower", "normalizeIndex_mem",
    "pattern_card", "pattern_bounds", "pattern_transpose", "pattern_no_fixed",
    "representativeFlags_eq"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def need(condition, message):
    if not condition:
        raise ValueError(message)


def record(path):
    return {"path": path.relative_to(HERE).as_posix(), "bytes": path.stat().st_size,
            "sha256": sha(path)}


def declarations(code):
    starts = list(re.finditer(r"^(def|abbrev|theorem)\s+(\w+)\b", code, re.M))
    rows = {}
    for match in starts:
        stop = re.search(r"^(?:def|abbrev|theorem|#|end)\b", code[match.end():], re.M)
        end = match.end() + stop.start() if stop else len(code)
        text = code[match.start():end].strip()
        rows[match.group(2)] = {"kind": match.group(1), "text": text,
                              "header": text.partition(":=")[0].strip()}
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    source = HERE / (MODULE + ".lean")
    old = HERE / "reference/PatternNormalization35Review.v1.lean"
    need(sha(source) == EXPECTED_NEW and sha(old) == EXPECTED_OLD, "exact source hashes")
    prior_parser = HERE / "reference/verify-static-v1.py"
    need(sha(prior_parser) == "e70b862ae4bbe12656cc0dc89c7204ec5ee060770cac4dbe477a52120f08f45c",
         "exact prior lexical parser")
    strip = runpy.run_path(str(prior_parser))["lean_code"]
    before, after = strip(old.read_text()), strip(source.read_text())
    old_decls, new_decls = declarations(before), declarations(after)
    need(old_decls.keys() == new_decls.keys(), "identical declaration inventory")
    theorem_names = [n for n, d in old_decls.items() if d["kind"] == "theorem"]
    need(len(theorem_names) == 24, "24 original theorem names")
    need(all(new_decls[n]["header"] == old_decls[n]["header"] for n in theorem_names),
         "all theorem statements unchanged")
    definitions = [n for n, d in old_decls.items() if d["kind"] != "theorem"]
    need(all(new_decls[n] == old_decls[n] for n in definitions), "all definitions/data unchanged")
    changed = [n for n in theorem_names if old_decls[n]["text"] != new_decls[n]["text"]]
    need(changed == CHANGED, "exact three changed proof bodies")
    prints = re.findall(r"^#print axioms\s+(\w+)", after, re.M)
    need(prints == theorem_names, "unchanged exact 24 axiom reports")
    need(re.findall(r"^#check\s+(\w+)", after, re.M) == DIAGNOSTICS, "14 bounded progress markers")
    need(re.findall(r"^import\s+(\S+)", after, re.M) == ["PhysicalSymmetry35Review"], "unchanged import")
    forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "unsafe", "extern",
                 "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC"}
    need(not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", after)) & forbidden,
         "no proof bypass tokens")
    need(not re.search(r"#\s*eval\b", after), "no evaluation command")
    opening = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    stack = []
    for char in after:
        if char in opening:
            stack.append(opening[char])
        elif char in opening.values():
            need(bool(stack) and stack.pop() == char, "balanced delimiters")
    need(not stack, "balanced delimiters at end")
    receipt_path = HERE / "reference/failed-v3-receipt.json"
    need(sha(receipt_path) == "5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2",
         "exact genuine failed-run receipt")
    receipt = json.loads(receipt_path.read_text())
    modules = {row["module"]: row for row in receipt["compile_ledger"]["modules"]}
    failure = modules[MODULE]
    need(failure["source_sha256"] == EXPECTED_OLD and failure["exit_code"] == -9
         and failure["stopped_for"] is None and failure["compiler_errors"] == []
         and failure["elapsed_seconds"] == 862.556041713 and failure["timeout_seconds"] == 900,
         "exact observed failure, without inferred cause")
    for name, key in [("failed-v3-PatternNormalization35Review.jsonl", "stdout_sha256"),
                      ("failed-v3-PatternNormalization35Review.stderr.log", "stderr_sha256")]:
        p = HERE / "reference" / name
        need(p.stat().st_size == 0 and sha(p) == failure[key], "genuine empty compiler output")
    dependency = HERE / "reference/PhysicalSymmetry35Review.lean"
    need(modules["PhysicalSymmetry35Review"]["kernel_compile_success"] is True
         and modules["PhysicalSymmetry35Review"]["source_sha256"] == sha(dependency),
         "dependency source actually passed prior run")
    provenance = json.loads((HERE / "source-provenance.json").read_text())
    for row in provenance["references"]:
        need(record(HERE / row["path"]) == row, "reference hash " + row["path"])
    for row in provenance["protected_files"]:
        p = HERE.parent / row["path"]
        need(p.stat().st_size == row["bytes"] and sha(p) == row["sha256"], "frozen input " + row["path"])
    for p in HERE.rglob("*.json"):
        json.loads(p.read_text())
    for p in HERE.rglob("*.py"):
        ast.parse(p.read_text(), filename=str(p))
    result = {"status": "STATIC_REPAIR_CHECKS_PASS_V2_UNCOMPILED", "module": MODULE,
        "old_source_sha256": EXPECTED_OLD, "new_source": record(source),
        "theorems": ["Packing35.PatternNormalizationReview." + n for n in theorem_names],
        "theorem_count": 24, "axiom_report_count": 24, "changed_proof_bodies": changed,
        "unchanged_definitions": definitions, "all_24_statements_unchanged": True,
        "all_literal_data_unchanged": True, "diagnostics": DIAGNOSTICS,
        "exact_failed_receipt_sha256": sha(receipt_path), "prior_failure_cause_confirmed": False,
        "lean_executed": False, "kernel_checked": False, "official_checked": False,
        "full_root_accepted": False, "solver_search_performed": False,
        "source_lookup_only": provenance["primary_source_lookup"],
        "performance_improvement_measured": False,
        "limitation": "Static source/provenance checks only; all remaining finite reductions and repaired proof bodies require the actual pinned compiler."}
    if args.write:
        (HERE / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        actual = [record(p) for p in sorted(HERE.rglob("*")) if p.is_file() and p.name != "MANIFEST.json"]
        need(actual == manifest["files"], "exact frozen manifest")
    print(json.dumps({k: result[k] for k in ("status", "new_source", "theorem_count",
                                           "changed_proof_bodies", "kernel_checked")}, indent=2))


if __name__ == "__main__":
    main()
