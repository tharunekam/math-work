import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.Principal

namespace OrdinalRay

open Cardinal Ordinal
open scoped Cardinal

universe u

/-- Repeating a short ordinal fewer than cof(κ) times stays below any
nonzero additively principal κ. No regularity or cardinality assumption on κ
itself is needed. -/
theorem mul_lt_principal_of_small_index {κ a : Ordinal.{u}} (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (ha : a < κ) (γ : Ordinal.{u})
    (small : γ.card < κ.cof) : a * γ < κ := by
  induction γ using Ordinal.limitRecOn with
  | zero => simpa only [mul_zero] using pos
  | add_one γ ih =>
    rw [mul_add_one]
    exact closed (ih ((Ordinal.card_le_card (Order.le_succ γ)).trans_lt small)) ha
  | limit γ lim ih =>
    let r := fun x y : γ.ToType => x < y
    let F (x : γ.ToType) := a * Ordinal.typein r x
    have below : (⨆ x, F x) < κ := by
      apply Ordinal.iSup_lt_of_lt_cof (by simpa only [Cardinal.mk_toType] using small)
      intro x
      have cut : Ordinal.typein r x < γ := Ordinal.typein_lt_self x
      exact ih _ cut ((Ordinal.card_le_card cut.le).trans_lt small)
    have covered : a * γ ≤ ⨆ x, F x := by
      apply le_of_not_gt
      intro gap
      obtain ⟨d, hd, beyond⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit lim).mp gap
      have cast : d < Ordinal.type r := hd.trans_eq (Ordinal.type_toType _).symm
      obtain ⟨x,hx⟩ := Ordinal.typein_surj r cast
      have boundAt := Ordinal.le_iSup F x
      change a * Ordinal.typein r x ≤ _ at boundAt
      rw [hx] at boundAt
      exact beyond.not_ge boundAt
    exact covered.trans_lt below

end OrdinalRay

#print axioms OrdinalRay.mul_lt_principal_of_small_index
