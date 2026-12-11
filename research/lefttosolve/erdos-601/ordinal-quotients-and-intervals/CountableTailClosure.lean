import CanonicalEHM

/-! Closure of the ordinal partition property under countable limit tails. -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601

/-- An arbitrary positive limit ordinal remains positive after appending any
countable limit ordinal. The two general lemmas used here are due to TheWaler
in the accepted standalone formalization of Erdős–Hajnal–Milner. -/
theorem at_add_countable_limit {α β : Ordinal.{0}} (left : Order.IsSuccLimit α)
    (right : Order.IsSuccLimit β) (countable : β < ω_ 1)
    (positive : HasPathOrIndepSetOfType α) : HasPathOrIndepSetOfType (α + β) := by
  apply OMA.Erdos601EHM.attach_countable_limit left right countable positive
  intro δ one _ small
  exact OMA.Erdos601EHM.hasPathOrIndep_of_countable_limit _
    (small.trans_lt countable)
    (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (Order.one_le_iff_ne_zero.mp one))

/-- The universal graph conjecture is equivalent to checking just nonzero
multiples of the first uncountable ordinal. There is no size bound on γ. -/
theorem universal_iff_first_uncountable_multiples :
    (∀ α : Ordinal.{0}, Order.IsSuccLimit α → HasPathOrIndepSetOfType α) ↔
      ∀ γ : Ordinal.{0}, γ ≠ 0 → HasPathOrIndepSetOfType (ω_ 1 * γ) := by
  constructor
  · intro h γ nz
    exact h _ (Ordinal.isSuccLimit_mul_left (Cardinal.isSuccLimit_omega 1) (pos_iff_ne_zero.mpr nz))
  · intro h α lim
    let γ := α / ω_ 1
    let β := α % ω_ 1
    have split : ω_ 1 * γ + β = α := Ordinal.div_add_mod _ _
    have countable : β < ω_ 1 := Ordinal.mod_lt _ (Ordinal.omega_pos 1).ne'
    rw [← split] at lim ⊢
    by_cases gz : γ = 0
    · simpa [gz] using OMA.Erdos601EHM.hasPathOrIndep_of_countable_limit β countable
        (by simpa [gz] using lim)
    have left := Ordinal.isSuccLimit_mul_left (Cardinal.isSuccLimit_omega 1) (pos_iff_ne_zero.mpr gz)
    by_cases bz : β = 0
    · simpa [bz] using h γ gz
    have right : Order.IsSuccLimit β :=
      (Ordinal.isSuccLimit_add_iff.mp lim).resolve_right (fun t => bz t.1)
    exact at_add_countable_limit left right countable (h γ gz)

end OrdinalRay

#print axioms OrdinalRay.at_add_countable_limit
#print axioms OrdinalRay.universal_iff_first_uncountable_multiples
