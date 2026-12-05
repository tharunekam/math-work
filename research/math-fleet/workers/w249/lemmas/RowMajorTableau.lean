import HookModel
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

namespace TableauFleet

open OMA.S_mo_270482

/-- Row-major numbering is a standard filling of every finite cell set,
including a skew shape and the empty cell set. -/
noncomputable def rowMajorTableau (s : Finset Cell) : StandardTableau s := by
  classical
  let embed : Cell ↪ Lex Cell := toLex.toEmbedding
  let ordered := s.map embed
  let e : ↥s ≃ ↥ordered := {
    toFun x := ⟨embed x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
    invFun y := ⟨ofLex y.val, by
      obtain ⟨a,mem,eq⟩ := Finset.mem_map.mp y.property
      rw [← eq]
      exact mem⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let rank := (ordered.orderIsoOfFin (show ordered.card = s.card by simp [ordered])).symm
  refine ⟨e.trans rank.toEquiv, ?_, ?_⟩
  · intro a b hr hc
    change rank (e a) < rank (e b)
    apply rank.strictMono
    change toLex a.val < toLex b.val
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hr, hc⟩)
  · intro a b _ hr
    change rank (e a) < rank (e b)
    apply rank.strictMono
    change toLex a.val < toLex b.val
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)

theorem nonemptyStandardTableau (s : Finset Cell) : Nonempty (StandardTableau s) :=
  ⟨rowMajorTableau s⟩

end TableauFleet
