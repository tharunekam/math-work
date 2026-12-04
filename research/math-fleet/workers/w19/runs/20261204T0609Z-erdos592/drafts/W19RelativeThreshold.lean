/- SPDX-License-Identifier: Apache-2.0
The ordinal arithmetic at a possible limit block for the relative-trie
construction. These bounds alone do not imply extraction or graph edges.
-/
import W19FreedomBounds
namespace W19RelativeThreshold
open Ordinal W19FreedomBounds
universe u

theorem finite_left_absorb (n : ℕ) (hn : 0<n) {σ : Ordinal.{u}} (hσ : 0<σ) :
    (n : Ordinal.{u}) * ω ^ σ = ω ^ σ := by
  have h : (1 : Ordinal.{u}) ≤ σ := by
    simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_of_lt hσ
  obtain ⟨t,ht⟩ := exists_add_of_le h
  rw [ht,Ordinal.opow_add,Ordinal.opow_one,←mul_assoc,Ordinal.natCast_mul_omega0 hn]

theorem scale (d σ : Ordinal.{u}) (K : ℕ) (hk : 0<K) (hσ : 0<σ) :
    (((ω : Ordinal.{u}) ^ (ω ^ d)) ^ K) ^ (2 * (ω ^ σ)) = ω ^ (ω ^ (d+σ)) := by
  rw [omegaPower_natPow,← Ordinal.opow_mul,mul_assoc]
  have h₂ : (2 : Ordinal.{u}) * ω ^ σ = ω ^ σ := finite_left_absorb 2 (by decide) hσ
  rw [h₂,finite_left_absorb K hk hσ,←Ordinal.opow_add]

theorem bounded (d σ p r : Ordinal.{u}) (K : ℕ) (hk : 0<K) (hσ : 0<σ)
    (hr : r ≤ ω ^ σ) (hp : d+σ ≤ p) :
    (((ω : Ordinal.{u}) ^ (ω ^ d)) ^ K) ^ (2*r) ≤ ω ^ (ω ^ p) := by
  have hb : 0 < (((ω : Ordinal.{u}) ^ (ω ^ d)) ^ K) :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero))
  calc
    _ ≤ (((ω : Ordinal.{u}) ^ (ω ^ d)) ^ K) ^ (2*(ω^σ)) :=
      Ordinal.opow_le_opow_right hb (mul_le_mul_right' hr 2)
    _ = ω ^ (ω ^ (d+σ)) := scale d σ K hk hσ
    _ ≤ _ := (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr
      ((Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr hp)
end W19RelativeThreshold
