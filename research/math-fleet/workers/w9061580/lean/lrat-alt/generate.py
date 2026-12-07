"""Generate the stock Mathlib LRAT proof and its finite-coloring bridge."""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
sys.path.insert(0, str(LEAN))
import assemble


def resolution_code() -> str:
    source = assemble.strip_imports(LEAN / "Resolution.lean")

    def section(first: str, last: str) -> str:
        return source[source.index(first):source.index(last)]

    return "".join([
        section("namespace Fleet107", "theorem Clause.holds_both_left"),
        section("def Clause.cut", "theorem Clause.holds_cut"),
        section("def pivotIndex", "theorem Clause.holds_resolve"),
        section("def taut", "theorem holds_read"),
        section("def withParents", "theorem holds_parents"),
        section("structure Step", "def next"),
        section("def empty", "theorem refute"),
        "end Fleet107\n",
    ])


def compress_core(rows, initial):
    needed = sorted({parent for parents, _ in rows for parent in parents if parent <= initial})
    if not needed or not needed[0] > 0:
        raise ValueError("invalid initial references")
    renumber = {old: new for new, old in enumerate(needed, 1)}
    renumber.update({initial + i: len(needed) + i for i in range(1, len(rows)+1)})
    map_rows = [([renumber[parent] for parent in parents], extra) for parents, extra in rows]
    return sum(1 << index for index in needed), assemble.compress(map_rows), len(needed)


def create(tiny: bool, probe: bool, context_name: str, proof_name: str) -> str:
    if tiny:
        initial, n = 2, 1
        rows = [([2, 1], [])]
        header = "import Mathlib.Tactic.Sat.FromLRAT\n"
        base = "namespace Fleet107\ndef base : Array Clause := #[taut, ⟨2,0⟩, ⟨0,2⟩]\nend Fleet107\n"
    else:
        initial, n = 19657, 533
        rows = assemble.decode_records(LEAN.parent / "sat/h1-15-fixed-small.res.b64")
        header = (LEAN / "Bridge.lean").read_text()
        first, rest = header.split("\n", 1)
        header = first + "\nimport Mathlib.Tactic.Sat.FromLRAT\n" + rest
        base = assemble.strip_imports(LEAN / "Base.lean")
    mask, data, core_size = compress_core(rows, initial)
    tail = f"""namespace Fleet107

def initialSelection : Nat := {hex(mask)}
def initialCore := keepRows initialSelection base.toList

def checkInputs (mini : Bool) : String × String :=
  if mini then
    (cnfInput 1 [⟨2, 0⟩, ⟨0, 2⟩], lratLine [3,0,1,2,0])
  else
    (cnfInput {n} initialCore, lratInput {n} parentDictionary proofBlocks initialCore)

end Fleet107

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lrat_proof fleet107Lrat (Fleet107.checkInputs {str(probe).lower()}).1
  (Fleet107.checkInputs {str(probe).lower()}).2

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem fleet107_lrat_links :
    {context_name}.map Fleet107.asBits = Fleet107.initialCore := by decide +kernel

private theorem fleet107_lrat_invalid (v : Nat → Bool) : ¬ Fleet107.Valid v Fleet107.base :=
  Fleet107.refute_of_lrat _ {proof_name} _ _ fleet107_lrat_links v
"""
    if probe:
        tail = tail.split("private theorem fleet107_lrat_links")[0].rsplit("set_option maxRecDepth", 1)[0]
        tail += "\n#print fleet107Lrat\n"
    elif tiny:
        tail += "\n#print axioms fleet107_lrat_invalid\n"
    else:
        tail += "\ntheorem OMA.solution : " + assemble.target_type + " :=\n"
        tail += "  Fleet107.target_of_invalid_base fleet107_lrat_invalid\n"
    result = "\n".join([header, resolution_code(), base, assemble.numeric_source(),
                         (HERE / "Format.lean.inc").read_text(), data, tail])
    if len(result.encode()) > 524288 or '"' in result or (not tiny and not probe and '#print' in result):
        raise ValueError("submission does not fit the source constraints")
    print(f"{len(rows)} checked LRAT additions, {core_size} active initial clauses, {len(result.encode())} bytes")
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--tiny", action="store_true")
    p.add_argument("--probe", action="store_true", help="Print the two-unit theorem with production declarations in scope")
    p.add_argument("--probe-log", type=Path, help="Read the exact generated auxiliary names from the corresponding probe's output")
    p.add_argument("--context-name")
    p.add_argument("--proof-name")
    args = p.parse_args()
    context, proof = args.context_name, args.proof_name
    if args.probe_log:
        source = args.probe_log.read_text()
        found = re.search(r"Sat\.Fmla\.refute\s+(fleet107Lrat\.ctx_[0-9_]+)\s+(fleet107Lrat\.proof_[0-9_]+)", source)
        if not found:
            p.error("the probe output does not contain the generated Sat.Fmla.refute application")
        context, proof = found.groups()
    if not args.probe and not (context and proof):
        p.error("supply --probe-log or both names from the matching compiled probe")
    args.output.write_text(create(args.tiny, args.probe, context, proof))


if __name__ == "__main__":
    main()
