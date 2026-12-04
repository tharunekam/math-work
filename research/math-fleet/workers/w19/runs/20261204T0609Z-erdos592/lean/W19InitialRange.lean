/-
SPDX-License-Identifier: Apache-2.0

Exact initial range of the canonical Erdős 592 predicate, below the least
three-summand exponent. This combines actual named positive and negative
prerequisites, not assumptions that they hold in the literature. The
small explicit exponent argument is ordinal arithmetic; it does not use
diagonal monotonicity of the Ramsey property.
-/

import W19ClassBNegative
import W19Specker
import W19ChangPositive
import W19SchipperusTwoPositive

namespace W19InitialRange

open Cardinal Ordinal W19OrdinalFrontier

universe u

theorem ordinal_lt_three_cases {γ : Ordinal.{u}} (h : γ < 3) :
    γ = 0 ∨ γ = 1 ∨ γ = 2 := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (h.trans (Ordinal.natCast_lt_omega0 3))
  have hn : n < 3 := by exact_mod_cast h
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp

theorem omega_square_exponent :
    (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) = ω ^ (2 : ℕ) := by
  have he : ((2 : ℕ) : Ordinal.{u}) = 2 := by norm_num
  calc
    (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) = ω ^ ((2 : ℕ) : Ordinal.{u}) :=
      congrArg (fun e : Ordinal.{u} => (ω : Ordinal.{u}) ^ e) he.symm
    _ = (ω : Ordinal.{u}) ^ (2 : ℕ) := Ordinal.opow_natCast _ 2

/-- The full countable initial segment is known exactly: 0, 1, 2, omega,
and omega squared are precisely the affirmative exponents below omega cubed.
The boundary exponent itself is not covered. -/
theorem iff_before_first_open (β : Ordinal.{u}) (hc : β.card ≤ ℵ₀)
    (hlt : β < (ω : Ordinal.{u}) ^ (3 : Ordinal.{u})) :
    Ramsey β ↔ β = 0 ∨ β = 1 ∨ β = 2 ∨ β = ω ∨ β = ω ^ (2 : Ordinal.{u}) := by
  constructor
  · intro hr
    by_cases hsmall : β < 3
    · rcases ordinal_lt_three_cases hsmall with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have hbig : 3 ≤ β := le_of_not_gt hsmall
      have hpr : IsPrincipal (· + ·) β := by
        by_contra hnp
        exact (W19ClassBNegative.countable_ClassB_negative β hc ⟨hbig, hnp⟩) hr
      rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hpr with hz | ⟨γ, hγ⟩
      · exact Or.inl hz
      · change (ω : Ordinal.{u}) ^ γ = β at hγ
        have hp : (ω : Ordinal.{u}) ^ γ < ω ^ (3 : Ordinal.{u}) := by
          rw [hγ]
          exact hlt
        have hγlt : γ < (3 : Ordinal.{u}) :=
          (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hp
        rcases ordinal_lt_three_cases hγlt with h | h | h
        · exact Or.inr (Or.inl (by simpa only [h, Ordinal.opow_zero] using hγ.symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [h, Ordinal.opow_one] using hγ.symm))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [h] using hγ.symm))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact W19SmallRamsey.Ramsey_zero
    · exact W19SmallRamsey.Ramsey_one
    · exact W19Specker.Ramsey_two
    · exact W19ChangPositive.ordinalCardinalRamsey_omega_opow_omega 3
    · unfold Ramsey
      rw [omega_square_exponent]
      exact W19SchipperusTwoPositive.ordinalCardinalRamsey_double_omega_square

end W19InitialRange
