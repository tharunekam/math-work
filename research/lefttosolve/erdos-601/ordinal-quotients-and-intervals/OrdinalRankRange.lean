import Mathlib.SetTheory.Ordinal.Family

namespace OrdinalRay

open Ordinal

universe u

/-- A strictly increasing rank whose values constitute exactly the ordinals
below β determines the order type of the given well-order. -/
theorem type_eq_of_rank_range {V : Type u} (r : V → V → Prop) [IsWellOrder V r]
    (β : Ordinal.{u}) (rank : V → Ordinal.{u})
    (increase : ∀ x y, r x y → rank x < rank y)
    (below : ∀ x, rank x < β) (fills : ∀ b < β, ∃ x, rank x = b) :
    Ordinal.type r = β := by
  let s := fun x y : β.ToType => x < y
  have whole : Ordinal.type s = β := Ordinal.type_toType β
  let put (x : V) := Ordinal.enum s ⟨rank x, (below x).trans_eq whole.symm⟩
  let e : r ↪r s := RelEmbedding.ofMonotone put fun x y h =>
    Ordinal.enum_lt_enum.mpr (increase x y h)
  have onto : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := fills _ ((Ordinal.typein_lt_type s y).trans_eq whole)
    refine ⟨x, Ordinal.typein_injective s ?_⟩
    change Ordinal.typein s (Ordinal.enum s _) = _
    rw [Ordinal.typein_enum]
    exact hx
  exact (RelIso.ofSurjective e onto).ordinalType_congr.trans whole

end OrdinalRay

#print axioms OrdinalRay.type_eq_of_rank_range
