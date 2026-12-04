#!/usr/bin/env python3
"""Offline integrity checks only; this is not a Lean checker or SAT search."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil


THEOREMS = [
    "project_tile_representable",
    "hole_value_iff",
    "Primitive.physical",
    "formula_physical",
    "physical_not_unsat_relabel",
]
DEFINITIONS = [
    "CatalogComplete", "CatalogInjective", "valuation", "candidatesAt",
    "Primitive.valid", "Primitive.clause", "formula",
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments(source: str) -> str:
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(source):
        pair = source[i:i + 2]
        if pair == "/-":
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            out.extend("  ")
            i += 2
        elif not depth and pair == "--":
            end = source.find("\n", i)
            if end == -1:
                end = len(source)
            out.extend(" " * (end - i))
            i = end
        else:
            out.append(source[i] if not depth or source[i] == "\n" else " ")
            i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(out)


def check_delimiters(source: str) -> None:
    opening = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    closing = set(opening.values())
    stack: list[str] = []
    for char in source:
        if char in opening:
            stack.append(opening[char])
        elif char in closing:
            assert stack and stack.pop() == char, "Mismatched source delimiter"
    assert not stack, "Unclosed source delimiter"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path,
                        default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    here = Path(__file__).resolve().parent
    provenance = json.loads((here / "source-provenance.json").read_text())
    checked = []
    for item in provenance["files"]:
        path = workspace / item["path"]
        digest = sha256(path)
        assert digest == item["sha256"], f"Hash mismatch: {item['path']}"
        assert path.stat().st_size == item["bytes"], f"Size mismatch: {item['path']}"
        checked.append({"path": item["path"], "sha256": digest})

    module = here / "RegionEncoding35Review.lean"
    code = strip_comments(module.read_text())
    imports = re.findall(r"^import\s+(\S+)", code, flags=re.MULTILINE)
    theorems = re.findall(r"^theorem\s+([\w.]+)", code, flags=re.MULTILINE)
    definitions = re.findall(r"^def\s+([\w.]+)", code, flags=re.MULTILINE)
    inductives = re.findall(r"^inductive\s+(\w+)", code, flags=re.MULTILINE)
    prints = re.findall(r"^#print axioms\s+([\w.]+)", code, flags=re.MULTILINE)
    assert imports == ["Projection35Review", "Encoding35"], imports
    assert theorems == THEOREMS, theorems
    assert definitions == DEFINITIONS, definitions
    assert inductives == ["Variable", "Primitive"], inductives
    assert prints == THEOREMS, prints
    prohibited = re.findall(
        r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|partial|implemented_by)\b", code)
    assert not prohibited, prohibited
    assert "OMA.S_oeis_a214294.main" not in code
    assert re.search(r"^namespace Packing35\.RegionEncodingReview\s*$", code, re.MULTILINE)
    assert re.search(r"^end Packing35\.RegionEncodingReview\s*$", code, re.MULTILINE)
    assert "(Primitive.clause catalog shape q).eval" in code
    assert "(formula catalog shape qs).eval" in code
    assert "CNF.unsat_relabel_iff" in code
    check_delimiters(code)

    result = {
        "status": "STATIC_CHECKS_PASSED_NOT_KERNEL_CHECKED",
        "module": "RegionEncoding35Review",
        "source_sha256": sha256(module),
        "source_bytes": module.stat().st_size,
        "imports": imports,
        "theorems": [f"Packing35.RegionEncodingReview.{name}" for name in theorems],
        "theorem_count": len(theorems),
        "axiom_print_count": len(prints),
        "definitions": definitions,
        "inductives": inductives,
        "source_pins_checked": checked,
        "prohibited_tokens": prohibited,
        "source_delimiters_balanced": True,
        "local_lean_on_path": shutil.which("lean") is not None,
        "lean_executed": False,
        "kernel_checked": False,
        "network_accessed": False,
        "sat_search_performed": False,
        "official_checked": False,
        "full_root_accepted": False,
        "limitation": "Static source-integrity checks only; real Lean compilation and axiom audits remain required.",
    }
    (here / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in (
        "status", "source_sha256", "theorem_count", "axiom_print_count",
        "local_lean_on_path", "lean_executed", "kernel_checked")}, indent=2))


if __name__ == "__main__":
    main()
