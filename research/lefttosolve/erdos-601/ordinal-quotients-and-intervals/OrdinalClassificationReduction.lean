import SuccessorStar
import UncountablePartCriterion

/-! # Reduction of the ordinal graph partition classification -/

namespace OrdinalRay

open Ordinal Erdos601 SimpleGraph

theorem at_one_ordinal : HasPathOrIndepSetOfType (1 : Ordinal.{0}) := by
  intro G
  refine Or.inr ⟨Set.univ, (isIndepSet_iff _).mpr ?_, ?_⟩
  · intro x _ y _ ne
    exact (ne (Subsingleton.elim x y)).elim
  · let e := (OrderIso.Set.univ : (Set.univ : Set (1 : Ordinal.{0}).ToType) ≃o _)
    exact e.toRelIsoLT.ordinalType_congr.trans (Ordinal.type_toType 1)

/-- Among countable ordinals, exactly 0, 1 and the limit ordinals satisfy
the ray partition relation. A star supplies an explicit negative witness at
every other countable ordinal. -/
theorem countable_ordinal_criterion (α : Ordinal.{0}) (small : α < ω_ 1) :
    HasPathOrIndepSetOfType α ↔ α = 0 ∨ α = 1 ∨ Order.IsSuccLimit α := by
  constructor
  · intro h
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with z | ⟨β, e⟩ | l
    · exact Or.inl z
    · by_cases bz : β = 0
      · right; left; simpa [bz] using e.symm
      · exact (not_at_nontrivial_successor β (pos_iff_ne_zero.mpr bz) (e.symm ▸ h)).elim
    · exact Or.inr (Or.inr l)
  · rintro (rfl | rfl | l)
    · exact at_empty_ordinal
    · exact at_one_ordinal
    · exact OMA.Erdos601EHM.hasPathOrIndep_of_countable_limit α small l

/-- All nontrivial successor cases are negative. For arbitrary limits the
only undetermined truth values are at nonzero multiples of ω₁. -/
theorem ordinal_criterion_via_uncountable_part (α : Ordinal.{0}) :
    HasPathOrIndepSetOfType α ↔ α = 0 ∨ α = 1 ∨
      (Order.IsSuccLimit α ∧ HasPathOrIndepSetOfType (ω_ 1 * (α / ω_ 1))) := by
  constructor
  · intro h
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with z | ⟨β, e⟩ | l
    · exact Or.inl z
    · by_cases bz : β = 0
      · right; left; simpa [bz] using e.symm
      · exact (not_at_nontrivial_successor β (pos_iff_ne_zero.mpr bz) (e.symm ▸ h)).elim
    · exact Or.inr (Or.inr ⟨l, (at_limit_iff_uncountable_part α l).mp h⟩)
  · rintro (rfl | rfl | ⟨l, left⟩)
    · exact at_empty_ordinal
    · exact at_one_ordinal
    · exact (at_limit_iff_uncountable_part α l).mpr left

end OrdinalRay

#print axioms OrdinalRay.at_one_ordinal
#print axioms OrdinalRay.countable_ordinal_criterion
#print axioms OrdinalRay.ordinal_criterion_via_uncountable_part
