/- SPDX-License-Identifier: Apache-2.0
Every open interval with endpoints omega^(delta+3) and omega^(delta+omega)
is negative once the trailing-four family is known.
-/
import W19FiniteCoreFrontier
namespace W19ShiftedBands
open Ordinal Cardinal W19OrdinalFrontier
universe u

theorem finite_tail {δ γ : Ordinal.{u}} (hlo : δ+3 < γ) (hhi : γ < δ+ω) :
    ∃ m : ℕ, γ=(δ+(m : Ordinal.{u}))+4 := by
  have hd : δ ≤ γ := le_trans (show δ ≤ δ+3 from le_self_add) hlo.le
  obtain ⟨e,he⟩ := exists_add_of_le hd
  rw [he] at hlo hhi
  have h₁ : (3 : Ordinal.{u}) < e := (add_lt_add_iff_left δ).mp hlo
  have h₂ : e < ω := (add_lt_add_iff_left δ).mp hhi
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h₂
  have hnat : 3 < n := by exact_mod_cast h₁
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+4 := ⟨n-4,by omega⟩
  exact ⟨m,by simpa [Nat.cast_add,add_assoc] using he⟩

theorem negative_band_of_suffix
    (neg : ∀ η : Ordinal.{u}, η.card ≤ ℵ₀ → ¬Ramsey ((ω : Ordinal.{u}) ^ (η+4)))
    (δ β : Ordinal.{u}) (hc : δ.card ≤ ℵ₀) (hb : β.card ≤ ℵ₀)
    (hlo : (ω : Ordinal.{u}) ^ (δ+3) < β) (hhi : β < ω ^ (δ+ω)) : ¬ Ramsey β := by
  intro hr
  have h₃ : (3 : Ordinal.{u}) ≤ δ+3 := by
    simpa using add_le_add_right (show (0 : Ordinal.{u}) ≤ δ from bot_le) (3 : Ordinal.{u})
  have h₁ : (1 : Ordinal.{u}) ≤ δ+3 := (by norm_num : (1 : Ordinal.{u}) ≤ 3).trans h₃
  have hω : (ω : Ordinal.{u}) ≤ ω ^ (δ+3) := by
    simpa only [Ordinal.opow_one] using (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr h₁
  have hbig : (3 : Ordinal.{u}) ≤ β := (Ordinal.natCast_lt_omega0 3).le.trans (hω.trans hlo.le)
  have hp : IsPrincipal (· + ·) β := by
    by_contra h
    exact W19ClassBNegative.countable_ClassB_negative β hb ⟨hbig,h⟩ hr
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hp with hz|⟨γ,hγ⟩
  · rw [hz] at hbig
    exact (not_le_of_gt (by norm_num : (0 : Ordinal.{u})<3)) hbig
  · change (ω : Ordinal.{u}) ^ γ = β at hγ
    rw [← hγ] at hlo hhi hr
    have hlo' := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hlo
    have hhi' := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hhi
    obtain ⟨m,hm⟩ := finite_tail hlo' hhi'
    rw [hm] at hr
    have hc' : (δ+(m:Ordinal.{u})).card ≤ ℵ₀ := by
      rw [Ordinal.card_add,Ordinal.card_natCast]
      calc
        δ.card + (m:Cardinal.{u}) ≤ ℵ₀ + ℵ₀ := add_le_add hc (Cardinal.natCast_lt_aleph0 m).le
        _ = ℵ₀ := by simp
    exact neg _ hc' hr
end W19ShiftedBands
