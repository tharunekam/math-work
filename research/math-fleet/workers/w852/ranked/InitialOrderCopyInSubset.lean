import Mathlib.SetTheory.Cardinal.Ordinal

/-! Order embeddings into full-cardinality subsets of an initial ordinal. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

universe u

/-- A full-size subset of an initial ordinal contains an order copy of the
whole initial ordinal, even when the cardinal is singular. -/
theorem initial_order_copy_in_full_set (κ : Cardinal.{u}) (A : Set κ.ord.ToType)
    (size : κ ≤ #A) :
    ∃ e : (fun x y : κ.ord.ToType => x < y) ↪r (fun x y : κ.ord.ToType => x < y),
      ∀ x, e x ∈ A := by
  classical
  have fit : typeLT κ.ord.ToType ≤ typeLT A := by
    rw [Ordinal.type_toType]
    apply Cardinal.ord_le.mpr
    simpa using size
  let f := (Ordinal.type_le_iff'.mp fit).some
  exact ⟨f.trans (Subtype.relEmbedding (fun x y : κ.ord.ToType => x < y) (· ∈ A)),
    fun x => (f x).property⟩

end OrdinalRay

#print axioms OrdinalRay.initial_order_copy_in_full_set
