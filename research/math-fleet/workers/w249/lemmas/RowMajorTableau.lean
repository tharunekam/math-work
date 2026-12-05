import HookModel
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

namespace TableauFleet

open OMA.S_mo_270482

/-- Row-major numbering is a standard filling of every finite cell set,
including a skew shape and the empty cell set. -/
noncomputable def rowMajorTableau (s : Finset Cell) : StandardTableau s := by
  classical
  let key : ↥s → Lex (ℕ × ℕ) := fun c => toLex c.val
  let _ : LinearOrder ↥s := LinearOrder.lift' key (by
    intro a b h
    exact Subtype.ext (toLex.injective h))
  let rank := (Fintype.orderIsoFinOfCardEq (↥s) (Fintype.card_coe s)).symm
  refine ⟨rank.toEquiv, ?_, ?_⟩
  · intro a b hr hc
    apply rank.strictMono
    change toLex a.val < toLex b.val
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hr, hc⟩)
  · intro a b _ hr
    apply rank.strictMono
    change toLex a.val < toLex b.val
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)

theorem nonemptyStandardTableau (s : Finset Cell) : Nonempty (StandardTableau s) :=
  ⟨rowMajorTableau s⟩

end TableauFleet
