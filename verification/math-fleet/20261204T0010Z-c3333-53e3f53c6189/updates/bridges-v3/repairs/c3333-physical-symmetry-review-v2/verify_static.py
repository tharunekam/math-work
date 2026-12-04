#!/usr/bin/env python3
"""Offline proof-repair checks. No Lean, solver, Git, or network invocation."""
from __future__ import annotations

import argparse
import ast
import difflib
import hashlib
import json
from pathlib import Path
import re


SOURCE_SHA = "531263bfd5728b1cbd6be789fc0c26d4d0dd80e6aaf33f9ea00dfb8f85c406ec"
OLD_SOURCE_SHA = "1f205ce86980814551c859afc1a45f9b9dca3f8b938edaec131e7fa1da02f573"
FAILURE_SHA = "140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e"
MODULE = "PhysicalSymmetry35Review"
NAMESPACE = "Packing35.PhysicalSymmetryReview"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_code(source: str) -> str:
    out = []
    i = depth = 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            end = len(source) if end < 0 else end
            out.extend(" " * (end - i))
            i = end
        elif source[i] == '"':
            raise AssertionError("Unexpected string in this source")
        else:
            out.append(source[i])
            i += 1
    assert depth == 0
    return "".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    source = here / (MODULE + ".lean")
    old_source = here / "reference/v1-PhysicalSymmetry35Review.lean"
    assert sha(source) == SOURCE_SHA and sha(old_source) == OLD_SOURCE_SHA
    old = old_source.read_text()
    repairs = [
        ("  simp only [reflectCell, flipRow_involutive]\n",
         "  change (flipRow (flipRow r), c) = (r, c)\n"
         "  exact congrArg (fun s : ℕ => (s, c)) (flipRow_involutive r)\n"),
        ("  simp only [budgets, reflect_cornerBudget]\n",
         "  simp only [budgets, reflect_cornerBudget] <;> rfl\n"),
    ]
    expected = old
    for before, after in repairs:
        assert expected.count(before) == 1
        expected = expected.replace(before, after)
    assert source.read_text() == expected
    expected_diff = "".join(difflib.unified_diff(
        old.splitlines(keepends=True), expected.splitlines(keepends=True),
        fromfile="c3333-physical-symmetry-review/PhysicalSymmetry35Review.lean",
        tofile="c3333-physical-symmetry-review-v2/PhysicalSymmetry35Review.lean"))
    assert (here / "source.diff").read_text() == expected_diff
    code = lean_code(expected)
    old_code = lean_code(old)
    imports = re.findall(r"^import\s+(\S+)", code, re.M)
    theorems = re.findall(r"^theorem\s+(\w+)", code, re.M)
    prints = re.findall(r"^#print axioms\s+(\w+)", code, re.M)
    headers = re.findall(r"^theorem\s+[\s\S]*?:=\s*by\b", code, re.M)
    assert headers == re.findall(r"^theorem\s+[\s\S]*?:=\s*by\b", old_code, re.M)
    assert theorems == prints and len(theorems) == 37 and len(set(theorems)) == 37
    assert imports == ["Geometry35"]
    assert re.findall(r"^namespace\s+(\S+)", code, re.M) == [NAMESPACE]
    assert re.findall(r"^end\s+(\S+)", code, re.M) == [NAMESPACE]
    forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "unsafe",
                 "extern", "implemented_by", "run_elab", "run_meta", "run_tac",
                 "partial", "debug.skipKernelTC"}
    tokens = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code))
    assert not tokens & forbidden
    assert not re.search(r"#\s*eval\b", code)
    opening = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    stack = []
    for char in code:
        if char in opening:
            stack.append(opening[char])
        elif char in opening.values():
            assert stack and stack.pop() == char
    assert not stack
    for path in here.rglob("*.json"):
        json.loads(path.read_text())
    for path in here.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    failure_path = here / "reference/bridge-v2-failure-receipt.json"
    assert sha(failure_path) == FAILURE_SHA and failure_path.stat().st_size == 101923
    failure = json.loads(failure_path.read_text())
    assert failure["helper_check_passed"] is False
    assert failure["packet_revision"] == 2 and failure["module_count"] == 12
    assert failure["theorem_count"] == 189
    assert failure["diagnostic_audit_scope"] == "successful_modules_only"
    assert failure["observed_axiom_report_count"] == 53
    rows = [r for r in failure["compile_ledger"]["modules"] if r["module"] == MODULE]
    assert len(rows) == 1
    row = rows[0]
    assert row["source_sha256"] == OLD_SOURCE_SHA
    assert row["kernel_compile_success"] is False and row["exit_code"] == 1
    errors = row["compiler_errors"]
    assert len(errors) == 2 and all(e["kind"] == "Tactic.unsolvedGoals" for e in errors)
    assert "flipRow (flipRow r)" in errors[0]["data"]
    assert "!false" in errors[1]["data"] and "!true" in errors[1]["data"]
    provenance = json.loads((here / "source-provenance.json").read_text())
    for item in provenance["packet_inputs"]:
        path = here / item["path"]
        assert sha(path) == item["sha256"] and path.stat().st_size == item["bytes"]
    for item in provenance["protected_workspace_files"]:
        path = here.parent / item["path"]
        assert sha(path) == item["sha256"] and path.stat().st_size == item["bytes"]
    finite = json.loads((here / "reference/v1-finite-audit.json").read_text())
    assert finite["source_sha256"] == OLD_SOURCE_SHA
    assert finite["audit_script_sha256"] == sha(here / "reference/v1-audit_physical_symmetry.py")
    assert finite["legal_placements"] == 4356 and finite["overlap_edges"] == 128124
    assert finite["total_distinct_tile_pairs"] == 9485190
    assert finite["kernel_checked"] is False and finite["lean_executed"] is False
    assert failure["pins"] == provenance["pins"]
    result = {
        "status": "ACTUAL_COMPILER_PROOF_REPAIRS_STATICALLY_CHECKED_UNCOMPILED",
        "module": MODULE, "source_sha256": sha(source), "source_bytes": source.stat().st_size,
        "previous_source_sha256": OLD_SOURCE_SHA, "imports": imports,
        "theorems": [NAMESPACE + "." + name for name in theorems],
        "theorem_count": 37, "axiom_print_count": 37,
        "exactly_two_proof_body_repairs": True,
        "all_theorem_statements_and_definitions_unchanged": True,
        "actual_failure_receipt_sha256": FAILURE_SHA,
        "actual_two_errors_matched": True,
        "source_policy_and_delimiters_pass": True,
        "original_finite_audit_preserved_not_rerun": True,
        "python_syntax_and_json_valid": True,
        "lean_executed": False, "kernel_checked": False, "network_accessed": False,
        "solver_search_performed": False, "official_checked": False,
        "full_root_accepted": False, "publication_ready": False,
        "limitation": "Proof text repair checked against actual diagnostics; pinned Lean compilation remains required."
    }
    if args.write:
        (here / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.check_manifest:
        manifest = json.loads((here / "MANIFEST.json").read_text())
        expected_paths = {r["path"] for r in manifest["files"]}
        actual_paths = {str(p.relative_to(here)) for p in here.rglob("*")
                        if p.is_file() and p.name != "MANIFEST.json"}
        assert expected_paths == actual_paths
        for item in manifest["files"]:
            path = here / item["path"]
            assert sha(path) == item["sha256"] and path.stat().st_size == item["bytes"]
        assert manifest["kernel_checked"] is False
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
