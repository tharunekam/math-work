import CoverageExtension
import CoverageRooted

namespace Erdos132.Coverage
open Erdos132.PatternRestriction

theorem rooted_eq_addRow (n parent row : Nat) : rooted n parent row =
    addRow (packed n parent) (fun i => digit row i.val) := by
  funext i j
  simp only [rooted, addRow, label, lower, upper, min_def, max_def]

/-- Each positively evaluated rooted witness gives a geometric embedding into
the actual row constructed by the exhaustive induction. -/
def rootedEmbedding {m n parent row small word : Nat} (h : RootValid m n parent row small word) :
    Embedding (packed m small) (addRow (packed n parent) (fun i => digit row i.val)) where
  site := ⟨site (Nat.zero_lt_succ n) word, h.1⟩
  colour := ⟨colour word, h.2.1⟩
  edges := by
    intro i j hij
    change label (addRow (packed n parent) (fun a => digit row a.val))
      (site (Nat.zero_lt_succ n) word i) (site (Nat.zero_lt_succ n) word j) =
      colour word (label (packed m small) i j)
    have e := h.2.2 i j hij
    rw [rooted_eq_addRow] at e
    simpa only [label, lower, upper, min_def, max_def] using e

end Erdos132.Coverage

#print axioms Erdos132.Coverage.rootedEmbedding
