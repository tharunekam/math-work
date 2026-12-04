#!/usr/bin/env python3
"""Read-only static checks for the frozen conditional NW normalization source."""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import shutil

MODULE = "PatternNormalization35Review"
NAMESPACE = "Packing35.PatternNormalizationReview"
SOURCE_SHA256 = "77beb8a805c47507feca3406d9f44eb4b410ca3bedf0403fb9218cad710652ae"
THEOREMS = [
    "catalogRows_size", "transposeRows_size", "catalogIndex_bounded",
    "transposeRaw_bounded", "transposeIndex_involutive", "transposeIndex_no_fixed",
    "representatives_card", "representatives_lower", "normalizeIndex_mem",
    "pattern_card", "pattern_bounds", "pattern_inside", "pattern_transpose",
    "pattern_no_fixed", "representativeFlags_eq", "representativeFlag_mem",
    "nwHoles_transpose", "transpose_c3333", "normalizeFamily_choice",
    "normalizeFamily_preserves", "normalizeFamily_c3333", "normalizeFamily_pattern",
    "physical_pattern_normalization", "physical_normalization_clause",
]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_code(source: str) -> str:
    """Strip nested comments and strings for the narrow static source gate."""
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
            out.append(" ")
            i += 1
            closed = False
            while i < len(source):
                if source[i] == "\\":
                    out.extend("  ")
                    i += 2
                elif source[i] == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                else:
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
            assert closed, "Unclosed string"
        else:
            out.append(source[i])
            i += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    source = here / (MODULE + ".lean")
    assert sha(source) == SOURCE_SHA256
    provenance = json.loads((here / "source-provenance.json").read_text())
    for item in provenance["packet_inputs"]:
        path = here / item["path"]
        assert sha(path) == item["sha256"] and path.stat().st_size == item["bytes"], item["path"]
    for item in provenance["protected_workspace_files"]:
        path = here.parent / item["path"]
        assert sha(path) == item["sha256"] and path.stat().st_size == item["bytes"], item["path"]
    for item in provenance["external_audit_inputs"]:
        path = here.parent / item["path"]
        assert sha(path) == item["sha256"] and path.stat().st_size == item["bytes"], item["path"]
    for pair in provenance["identical_source_pairs"]:
        assert (here / pair["copy"]).read_bytes() == (here.parent / pair["original"]).read_bytes(), pair
    for path in sorted(here.rglob("*.json")):
        json.loads(path.read_text())
    for path in sorted(here.rglob("*.py")):
        ast.parse(path.read_text(), filename=str(path))
    code = lean_code(source.read_text())
    imports = re.findall(r"^import\s+(\S+)", code, re.M)
    declarations = re.findall(r"^theorem\s+(\w+)", code, re.M)
    prints = re.findall(r"^#print axioms\s+(\w+)", code, re.M)
    assert imports == ["PhysicalSymmetry35Review"]
    assert declarations == prints == THEOREMS
    assert re.findall(r"^namespace\s+(\S+)", code, re.M) == [NAMESPACE]
    assert re.findall(r"^end\s+(\S+)", code, re.M) == [NAMESPACE]
    forbidden = {
        "sorry", "admit", "native_decide", "axiom", "constant", "unsafe", "extern",
        "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC",
    }
    tokens = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code))
    assert not tokens & forbidden, sorted(tokens & forbidden)
    assert not re.search(r"#\s*eval\b", code)
    assert "OMA.S_oeis_a214294.main" not in code
    assert re.findall(r"^theorem\s+(\w+)[\s\S]*?:=\s*by\b", code, re.M) == THEOREMS
    opening = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    stack = []
    for char in code:
        if char in opening:
            stack.append(opening[char])
        elif char in opening.values():
            assert stack and stack.pop() == char
    assert not stack
    audit = json.loads((here / "TABLE_AUDIT.json").read_text())
    assert audit["source_sha256"] == sha(source)
    assert audit["audit_script_sha256"] == sha(here / "audit_pattern_tables.py")
    assert audit["catalog_rows"] == 658 and audit["representative_count"] == 329
    assert audit["fixed_indices"] == audit["fixed_patterns"] == 0
    assert audit["saved_interface_transpose_nw_images_checked"] == 658
    assert audit["actual_last_clause_byte_exact"] is True
    assert audit["actual_last_clause_sha256"] == "20270d4b50c396e530da4f40c48a2c69c3d9dd5cb2a69a76ed84e71c3355c4b2"
    assert audit["lean_executed"] is False and audit["kernel_checked"] is False
    assert provenance["kernel_checked"] is False and provenance["included_in_frozen_launch_packet"] is False
    result = {
        "status": "STATIC_CHECKS_PASSED_NOT_KERNEL_CHECKED",
        "module": MODULE, "source_sha256": sha(source), "source_bytes": source.stat().st_size,
        "imports": imports, "theorems": [NAMESPACE + "." + name for name in THEOREMS],
        "theorem_count": len(THEOREMS), "axiom_print_count": len(prints),
        "packet_inputs_checked": provenance["packet_inputs"],
        "identical_source_pairs_checked": provenance["identical_source_pairs"],
        "protected_workspace_files_checked": provenance["protected_workspace_files"],
        "external_audit_inputs_checked": provenance["external_audit_inputs"],
        "actual_table_audit_sha256": sha(here / "TABLE_AUDIT.json"),
        "source_delimiters_balanced": True, "prohibited_tokens_absent": True,
        "python_syntax_and_json_valid": True,
        "local_lean_on_path": shutil.which("lean") is not None,
        "lean_executed": False, "kernel_checked": False,
        "solver_search_performed": False, "network_accessed": False,
        "official_checked": False, "full_root_accepted": False,
        "limitation": "Static integrity and independent finite table checks only; actual Lean elaboration, finite decide resource gates and axiom audits remain outstanding.",
    }
    if args.write:
        (here / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.check_manifest:
        manifest = json.loads((here / "MANIFEST.json").read_text())
        expected = {item["path"] for item in manifest["files"]}
        actual = {str(path.relative_to(here)) for path in here.rglob("*")
                  if path.is_file() and path.name != "MANIFEST.json"}
        assert expected == actual
        for item in manifest["files"]:
            path = here / item["path"]
            assert sha(path) == item["sha256"] and path.stat().st_size == item["bytes"]
        assert manifest["kernel_checked"] is False
    print(json.dumps({key: result[key] for key in (
        "status", "source_sha256", "source_bytes", "theorem_count",
        "axiom_print_count", "lean_executed", "kernel_checked")}, indent=2))


if __name__ == "__main__":
    main()
