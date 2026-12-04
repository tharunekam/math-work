/- SPDX-License-Identifier: Apache-2.0
A general negative gap between consecutive principal exponents. The
second statement isolates the fourth core in the interval (omega^3,omega^5).
-/
import W19InitialRange
namespace W19IsolatedCore
open Ordinal Cardinal W19OrdinalFrontier
universe u

private theorem above_three {β : Ordinal.{u}} (h : (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) < β) :
    (3 : Ordinal.{u}) ≤ β := by
  have hp : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) ≤ ω ^ (3 : Ordinal.{u}) :=
    (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr (by norm_num)
  rw [Ordinal.opow_one] at hp
  exact (Ordinal.natCast_lt_omega0 3).le.trans (hp.trans h.le)

theorem negative_gap {δ β : Ordinal.{u}} (hc : β.card ≤ ℵ₀) (hb : 3 ≤ β)
    (hlo : ω ^ δ < β) (hhi : β < ω ^ (δ+1)) : ¬ Ramsey β := by
  apply W19ClassBNegative.countable_ClassB_negative β hc
  refine ⟨hb,?_⟩
  intro h
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp h with hz | ⟨γ,hγ⟩
  · rw [hz] at hb; exact (not_le_of_gt (by norm_num : (0 : Ordinal.{u}) < 3)) hb
  · change (ω : Ordinal.{u}) ^ γ = β at hγ
    rw [← hγ] at hlo hhi
    have h₁ := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hlo
    have h₂ := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hhi
    exact (not_lt_of_ge (Order.succ_le_iff.mpr h₁)) (Order.succ_eq_add_one δ ▸ h₂)

theorem between_three_and_five {β : Ordinal.{u}} (hc : β.card ≤ ℵ₀)
    (hlo : (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) < β) (hhi : β < ω ^ (5 : Ordinal.{u}))
    (h4 : ¬ Ramsey ((ω : Ordinal.{u}) ^ (4 : Ordinal.{u}))) : ¬ Ramsey β := by
  rcases lt_trichotomy β ((ω : Ordinal.{u}) ^ (4 : Ordinal.{u})) with h | e | h
  · apply negative_gap hc (above_three hlo) hlo
    simpa only [show (3 : Ordinal.{u})+1=4 by norm_num] using h
  · exact e ▸ h4
  · apply negative_gap hc (above_three hlo) h
    simpa only [show (4 : Ordinal.{u})+1=5 by norm_num] using hhi

end W19IsolatedCore
