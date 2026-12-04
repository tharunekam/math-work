#!/usr/bin/env python3
"""Offline integrity checks for the isolated physical projection bridge.

This does not parse, elaborate or kernel-check Lean, and starts no search.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil


THEOREMS = [
    "project_subset",
    "project_isPacking",
    "project_covers",
    "regionHoles_eq",
    "packing_tile_size",
    "region_covered_or_hole",
    "region_hole_or_unique_tile",
    "impossible_of_physical_catalog_separator",
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments(source: str) -> str:
    """Strip nested Lean block comments and line comments, preserving newlines."""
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
    if depth:
        raise AssertionError("Unclosed Lean block comment")
    return "".join(out)


def check_delimiters(source: str) -> None:
    opening = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    closing = set(opening.values())
    stack: list[str] = []
    for char in source:
        if char in opening:
            stack.append(opening[char])
        elif char in closing:
            if not stack or stack.pop() != char:
                raise AssertionError("Mismatched source delimiter")
    if stack:
        raise AssertionError("Unclosed source delimiter")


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

    for pair in provenance["identical_source_pairs"]:
        assert (workspace / pair[0]).read_bytes() == (workspace / pair[1]).read_bytes(), pair

    module = here / "Projection35Review.lean"
    code = strip_comments(module.read_text())
    imports = re.findall(r"^import\s+(\S+)", code, flags=re.MULTILINE)
    theorems = re.findall(r"^theorem\s+(\w+)", code, flags=re.MULTILINE)
    prints = re.findall(r"^#print axioms\s+(\w+)", code, flags=re.MULTILINE)
    assert imports == ["Geometry35", "Component35Review"], imports
    assert theorems == THEOREMS, theorems
    assert prints == THEOREMS, prints
    prohibited = re.findall(
        r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|partial|implemented_by)\b", code)
    assert not prohibited, prohibited
    assert "OMA.S_oeis_a214294.main" not in code
    assert re.search(r"^namespace Packing35\.ProjectionReview\s*$", code, flags=re.MULTILINE)
    assert re.search(r"^end Packing35\.ProjectionReview\s*$", code, flags=re.MULTILINE)
    assert len(re.findall(r":=\s*by\b", code)) == len(THEOREMS)
    check_delimiters(code)

    result = {
        "status": "STATIC_CHECKS_PASSED_NOT_KERNEL_CHECKED",
        "module": "Projection35Review",
        "source_sha256": sha256(module),
        "source_bytes": module.stat().st_size,
        "imports": imports,
        "theorems": [f"Packing35.ProjectionReview.{name}" for name in theorems],
        "theorem_count": len(theorems),
        "axiom_print_count": len(prints),
        "source_pins_checked": checked,
        "identical_source_pairs_checked": provenance["identical_source_pairs"],
        "prohibited_tokens": prohibited,
        "source_delimiters_balanced": True,
        "local_lean_on_path": shutil.which("lean") is not None,
        "lean_executed": False,
        "kernel_checked": False,
        "network_accessed": False,
        "sat_search_performed": False,
        "official_checked": False,
        "full_root_accepted": False,
        "limitation": "Static source-integrity checks only; genuine Lean compilation and axiom audits remain required.",
    }
    (here / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in (
        "status", "source_sha256", "theorem_count", "axiom_print_count",
        "local_lean_on_path", "lean_executed", "kernel_checked")}, indent=2))


if __name__ == "__main__":
    main()
