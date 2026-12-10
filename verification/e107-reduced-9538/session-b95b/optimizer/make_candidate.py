"""Render a source-bound E107 numeric evaluator using persistent trie arrays.

Only proof-producing computation is changed in the first variant. The original
trusted resolution semantics, exact 990 cases and target theorem are retained.
No kernel claim is made by this generator; a rendered file requires Lean checks.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re


def render_shift_cut(source: str) -> str:
    original = (
        "def Clause.cut (a b : Clause) (p : Nat) : Clause :=\n"
        "  ⟨(a.pos ^^^ (2 ^ p)) ||| b.pos, a.neg ||| (b.neg ^^^ (2 ^ p))⟩"
    )
    replacement = (
        "def Clause.cut (a b : Clause) (p : Nat) : Clause :=\n"
        "  ⟨(a.pos ^^^ ((1 : Nat) <<< p)) ||| b.pos, a.neg ||| (b.neg ^^^ ((1 : Nat) <<< p))⟩"
    )
    assert source.count(original) == 1
    source = source.replace(original, replacement)
    start = source.index("theorem Clause.holds_cut ")
    stop = source.index("\ndef pivot", start)
    block = source[start:stop]
    assert block.count("[cut, Nat.testBit_") == 4
    block = block.replace("[cut, Nat.testBit_", "[cut, Nat.one_shiftLeft, Nat.testBit_")
    return source[:start] + block + source[stop:]


def render(original: str, array_source: str) -> str:
    start = original.index("namespace OMA.E107TraceSolver\n")
    stop = original.index("\nend OMA.E107TraceSolver", start)
    block = original[start:stop]
    before = block
    block = block.replace("private structure Machine where\n", "private structure Machine where\n")
    for field, old, new in [
        ("clauses", "Array RawClause", "E107Optimized.PArray RawClause"),
        ("watches", "Array (Array Nat)", "E107Optimized.PArray (Array Nat)"),
        ("value", "Array Nat", "E107Optimized.PArray Nat"),
        ("level", "Array Nat", "E107Optimized.PArray Nat"),
        ("why", "Array Nat", "E107Optimized.PArray Nat"),
        ("trail", "Array Nat := #[]", "E107Optimized.PArray Nat := E107Optimized.PArray.empty"),
        ("bounds", "Array Nat := #[]", "E107Optimized.PArray Nat := E107Optimized.PArray.empty"),
        ("steps", "Array Step := #[]", "E107Optimized.PArray Step := E107Optimized.PArray.empty"),
    ]:
        needle = f"  {field} : {old}"
        assert block.count(needle) == 1, needle
        block = block.replace(needle, f"  {field} : {new}")
    block = block.replace(
        "private def opp (l : Nat)",
        "private def fastAtD {α : Type} [Inhabited α] (xs : E107Optimized.PArray α) (i : Nat) : α :=\n"
        "  xs.getD i\nprivate def opp (l : Nat)",
        1,
    )
    block = re.sub(r"\batD s\.(clauses|watches|value|level|why|trail|bounds|steps)\b", r"fastAtD s.\1", block)
    block = block.replace("clauses := cs, watches := Array.replicate", "clauses := E107Optimized.PArray.ofArray cs, watches := E107Optimized.PArray.replicate")
    block = block.replace("value := Array.replicate", "value := E107Optimized.PArray.replicate")
    block = block.replace("level := Array.replicate", "level := E107Optimized.PArray.replicate")
    block = block.replace("why := Array.replicate", "why := E107Optimized.PArray.replicate")
    assert block != before
    assert "atD s." not in block
    # Imports remain exactly those of the original registered proof. The helper
    # is composed into that file, so the standalone Init import is unnecessary.
    assert array_source.startswith("import Init\n")
    helper = array_source.removeprefix("import Init\n")
    return original[:start] + helper + "\n" + block + original[stop:]


def render_checker(source: str, checker_source: str) -> str:
    marker = "namespace OMA.E107CompactProof\n"
    assert source.count(marker) == 1
    source = source.replace(marker, checker_source + "\n" + marker)
    marker = "private def selectedBase := E107VerifiedSelection.select selectedMask base\n"
    assert source.count(marker) == 1
    source = source.replace(marker, marker + "private def selectedTree := E107Optimized.PArray.ofArray selectedBase\n")
    start = source.index("private def traceChecks (db : Array Clause)")
    stop = source.index("private def splitHints :", start)
    block = source[start:stop]
    old_check = (
        "private def traceChecks (db : Array Clause) (steps : List Step) : Bool :=\n"
        "  decide (readClause (replay db steps) (db.size + steps.length - 1) = empty)"
    )
    assert old_check in block
    block = block.replace(old_check,
        "private def traceChecks (db : E107Optimized.Resolution.DB) (steps : List Step) : Bool :=\n"
        "  E107Optimized.Resolution.traceChecks db steps")
    block = block.replace("(db : Array Clause)", "(db : E107Optimized.Resolution.DB)")
    block = block.replace("¬ Valid v db", "¬ E107Optimized.Resolution.Valid v db")
    block = block.replace(
        "  refute db steps (db.size + steps.length - 1) (of_decide_eq_true h)",
        "  E107Optimized.Resolution.traceChecks_sound db steps h")
    block = block.replace("(caseDB db", "(E107Optimized.Resolution.caseDB db")
    block = block.replace("have hunit : Valid v", "have hunit : E107Optimized.Resolution.Valid v")
    block = block.replace("apply valid_more db hd", "apply E107Optimized.Resolution.valid_more db hd")
    source = source[:start] + block + source[stop:]
    source = source.replace(
        "splitChecks (caseDB selectedBase (unitsAt i.val))",
        "splitChecks (E107Optimized.Resolution.caseDB selectedTree (unitsAt i.val))")
    source = source.replace(
        "splitChecks_sound (v := valuation h) (caseDB selectedBase (unitsAt i.val))",
        "splitChecks_sound (v := valuation h) (E107Optimized.Resolution.caseDB selectedTree (unitsAt i.val))")
    marker = "  apply invalid\n  change Valid (valuation h) (caseDB selectedBase (unitsAt (choicesFor b)))"
    assert source.count(marker) == 1
    source = source.replace(marker,
        "  apply invalid\n  apply E107Optimized.Resolution.valid_of_array_case\n"
        "  change Valid (valuation h) (caseDB selectedBase (unitsAt (choicesFor b)))")
    return source


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("array", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--lazy-checker", type=Path)
    parser.add_argument("--fast-pivot", type=Path)
    parser.add_argument("--shift-cut", action="store_true")
    parser.add_argument("--split-window-goals", action="store_true")
    args = parser.parse_args()
    raw = args.source.read_bytes()
    original = raw.decode()
    assert hashlib.sha256(raw).hexdigest() == "26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb"
    rendered = render(original, args.array.read_text())
    if args.fast_pivot:
        pivot_source = args.fast_pivot.read_text()
        pivot_body = pivot_source.split("namespace Fleet107\n", 1)[1].split("\nend Fleet107", 1)[0].strip()
        old_pivot = "def pivotIndex (mask : Nat) : Nat := mask.log2"
        assert rendered.count(old_pivot) == 1
        rendered = rendered.replace(old_pivot, pivot_body)
    if args.shift_cut:
        rendered = render_shift_cut(rendered)
    assert not (args.checker and args.lazy_checker)
    if args.checker:
        rendered = render_checker(rendered, args.checker.read_text())
    if args.lazy_checker:
        rendered = render_checker(rendered, args.lazy_checker.read_text())
        rendered = rendered.replace("E107Optimized.Resolution", "E107Optimized.LazyResolution")
        rendered = rendered.replace(
            "private def selectedTree := E107Optimized.PArray.ofArray selectedBase",
            "private def selectedTree := E107Optimized.LazyResolution.ofArray selectedBase")
    if args.split_window_goals:
        rendered, count = re.subn(
            r"(private theorem e107Window_\d+_\d+ : E107Window e107DispatchCase \d+ \d+ := )by decide \+kernel",
            r"\1by\n  intro j\n  fin_cases j <;> decide +kernel", rendered)
        assert count == 31, count
    out = rendered.encode()
    assert len(out) <= 524288
    assert rendered.count("private def complete (i : Fin 990)") == 1
    assert rendered.endswith(original[original.index("theorem OMA.solution :"):])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(out)
    print(json.dumps({
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "rendered_sha256": hashlib.sha256(out).hexdigest(),
        "rendered_bytes": len(out),
        "changed_scope": "persistent untrusted reconstruction with lazy original-clause replay" if args.lazy_checker else "persistent untrusted trace reconstruction and sound trie replay" if args.checker else "untrusted SAT trace reconstruction only",
        "split_window_goals": args.split_window_goals,
        "fast_pivot": bool(args.fast_pivot),
        "shift_cut": args.shift_cut,
        "kernel_status": "UNVERIFIED",
    }, indent=2))


if __name__ == "__main__":
    main()
