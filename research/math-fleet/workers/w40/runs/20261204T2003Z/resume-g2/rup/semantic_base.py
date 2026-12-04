"""Assemble the shared original coloring-rule semantics for modular leaf verification."""
from pathlib import Path
import sys

p=Path(__file__).resolve().parent
s=p.parent.parent/"semantics"
def body(n):
    return (s/n).read_text().replace("import Mathlib\n","")

source=("import Std.Sat.CNF.Basic\n"
        +body("ColoringSemantics.lean")+"\n"
        +body("AtomEncoding.lean").split("def point (n : Nat)")[0]+"end W40Atoms\n"
        +body("ClauseRules.lean").split("def allValid (units")[0]+"end W40Rules\n"
        +(p/"Curry.tail").read_text())
# Use core tactics for the four-element case split and definally equal Fin tags.
source=source.replace("  fin_cases slot",
    "  have allSlots : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide\n  have hs := allSlots slot\n"
    "  rcases hs with rfl | rfl | rfl | rfl")
source=source.replace("by_contra hbad","apply Classical.byContradiction\n      intro hbad")
source=source.replace("simp [atomValue, auxiliary, auxiliaryMeaning, hend]", "exact decide_eq_true hend")
for token in ["hleft", "hright"]:
    source=source.replace("simpa [atomValue, auxiliary, auxiliaryMeaning] using "+token,
                          "exact of_decide_eq_true "+token)
Path(sys.argv[1]).write_text(source)
