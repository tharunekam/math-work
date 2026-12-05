import SparseCore

namespace Green17Bridge.FrontierSix.DPLL
open Green17Bridge.Sparse

abbrev Excluded (guard : List (Literal Nat)) : Prop :=
  ∀ f : Nat → Bool, counterexampleCNF.eval f = true → MatchesCube f guard → False

def rowCheck (guard : List (Literal Nat)) (rows : List Origin) : Bool :=
  rows.all (Origin.valid guard) &&
    RUP.replay (formula rows).clauses [([], (List.range rows.length).map (fun n => n + 1))]

theorem of_rows (guard : List (Literal Nat)) (rows : List Origin)
    (ok : rowCheck guard rows = true) : Excluded guard := by
  intro f hs hg
  have h := Bool.and_eq_true_iff.mp ok
  exact exclude rows guard [([], (List.range rows.length).map (fun n => n + 1))]
    h.1 h.2 f hs hg

theorem fork (guard : List (Literal Nat)) (cell : Nat)
    (yes : Excluded ((cell, true)::guard)) (no : Excluded ((cell, false)::guard)) :
    Excluded guard := by
  intro f hs hg
  have extend (b : Bool) (h : f cell = b) : MatchesCube f ((cell,b)::guard) := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hp
    · exact h
    · exact hg l hp
  cases h : f cell with
  | false => exact no f hs (extend false h)
  | true => exact yes f hs (extend true h)

end Green17Bridge.FrontierSix.DPLL
