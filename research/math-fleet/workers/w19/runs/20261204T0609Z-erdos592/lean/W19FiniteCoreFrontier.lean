/- SPDX-License-Identifier: Apache-2.0
Reduce the punctured interval below omega^omega to the negative finite
cores. Only the nonzero finite powers at least four enter this implication.
-/
import W19RangeFive
namespace W19FiniteCoreFrontier
open Ordinal Cardinal W19OrdinalFrontier W19InitialRange
universe u

theorem iff_of_finite_negatives
    (neg : ∀ n : ℕ, 4 ≤ n → ¬ Ramsey ((ω : Ordinal.{u}) ^ n))
    (β : Ordinal.{u}) (hc : β.card ≤ ℵ₀)
    (hi : β < (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}))
    (hne : β ≠ ω ^ (3 : Ordinal.{u})) :
    Ramsey β ↔ β = 0 ∨ β = 1 ∨ β = 2 ∨ β = ω ∨ β = ω ^ (2 : Ordinal.{u}) := by
  constructor
  · intro hr
    rcases lt_or_gt_of_ne hne with hlow|hhigh
    · exact (iff_before_first_open β hc hlow).mp hr
    have hp : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) ≤ ω ^ (3 : Ordinal.{u}) :=
      (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr (by norm_num)
    rw [Ordinal.opow_one] at hp
    have hb : 3 ≤ β := (Ordinal.natCast_lt_omega0 3).le.trans (hp.trans hhigh.le)
    have hpr : IsPrincipal (· + ·) β := by
      by_contra h
      exact W19ClassBNegative.countable_ClassB_negative β hc ⟨hb,h⟩ hr
    rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hpr with hz|⟨γ,hγ⟩
    · rw [hz] at hb; exact ((not_le_of_gt (by norm_num : (0 : Ordinal.{u})<3)) hb).elim
    · change (ω : Ordinal.{u}) ^ γ = β at hγ
      rw [← hγ] at hhigh hi hr
      have hg := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hi
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hg
      have hlarge : (3 : Ordinal.{u}) < (n : Ordinal.{u}) :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hhigh
      have hnat : 3 < n := by exact_mod_cast hlarge
      rw [Ordinal.opow_natCast] at hr
      exact (neg n (by omega) hr).elim
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact W19SmallRamsey.Ramsey_zero
    · exact W19SmallRamsey.Ramsey_one
    · exact W19Specker.Ramsey_two
    · exact W19ChangPositive.ordinalCardinalRamsey_omega_opow_omega 3
    · unfold Ramsey
      rw [omega_square_exponent]
      exact W19SchipperusTwoPositive.ordinalCardinalRamsey_double_omega_square
end W19FiniteCoreFrontier
