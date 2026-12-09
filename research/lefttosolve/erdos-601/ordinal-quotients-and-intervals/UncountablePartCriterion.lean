import CountableTailClosure
import ShortTailGraphReflection

/-! # The uncountable quotient criterion at limit ordinals -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601

theorem at_empty_ordinal : HasPathOrIndepSetOfType (0 : Ordinal.{0}) := by
  intro G
  exact Or.inr ⟨∅, by simp, Ordinal.type_eq_zero_of_empty _⟩

/-- For every limit ordinal, the registered predicate depends only on its
quotient upon division by the first uncountable ordinal. Removing the
countable remainder preserves its truth value in both directions. -/
theorem at_limit_iff_uncountable_part (α : Ordinal.{0}) (lim : Order.IsSuccLimit α) :
    HasPathOrIndepSetOfType α ↔ HasPathOrIndepSetOfType (ω_ 1 * (α / ω_ 1)) := by
  let γ := α / ω_ 1
  let β := α % ω_ 1
  have split : ω_ 1 * γ + β = α := Ordinal.div_add_mod _ _
  have bound : β < ω_ 1 := Ordinal.mod_lt _ (Ordinal.omega_pos 1).ne'
  have closed : Ordinal.IsPrincipal (· + ·) (ω_ 1 : Ordinal.{0}) :=
    by simpa using Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph (1 : Ordinal.{0}))
  change HasPathOrIndepSetOfType α ↔ HasPathOrIndepSetOfType (ω_ 1 * γ)
  constructor
  · intro full
    exact at_multiple_of_at_add_short closed bound (split.symm ▸ full)
  · intro left
    by_cases gz : γ = 0
    · have eq : β = α := by simpa [gz] using split
      exact OMA.Erdos601EHM.hasPathOrIndep_of_countable_limit α (eq ▸ bound) lim
    have leftLimit := Ordinal.isSuccLimit_mul_left (Cardinal.isSuccLimit_omega 1) (pos_iff_ne_zero.mpr gz)
    rw [← split] at lim ⊢
    by_cases bz : β = 0
    · simpa [bz] using left
    have right : Order.IsSuccLimit β :=
      (Ordinal.isSuccLimit_add_iff.mp lim).resolve_right (fun t => bz t.1)
    exact at_add_countable_limit leftLimit right bound left

end OrdinalRay

#print axioms OrdinalRay.at_empty_ordinal
#print axioms OrdinalRay.at_limit_iff_uncountable_part
