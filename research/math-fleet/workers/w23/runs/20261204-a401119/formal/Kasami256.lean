import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.AbsoluteArtinSchreier
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_thirteen_derivative_polynomial (x : K) :
    (x + 1) ^ 13 + x ^ 13 =
      (x ^ 2 + x) ^ 4 * (x ^ 2 + x) ^ 2 + (x ^ 2 + x) ^ 4 * (x ^ 2 + x) +
        (x ^ 2 + x) ^ 2 + (x ^ 2 + x) + 1 := by
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  linear_combination (x ^ 13 + 6 * x ^ 12 + 36 * x ^ 11 + 135 * x ^ 10 + 345 * x ^ 9 + 631 * x ^ 8 + 850 * x ^ 7 + 855 * x ^ 6 + 643 * x ^ 5 + 357 * x ^ 4 + 142 * x ^ 3 + 38 * x ^ 2 + 6 * x) * hchar

theorem kasami_six_fiber_certificate [Finite K] (b t : K)
    (hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0) (ht : t ^ 2 + t = b) :
    6 ≤ (differenceFiber 13 (1 : K) (b ^ 2)).ncard := by
  classical
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hneq {x y c : K} (h : (x - y) * c = 1) : x ≠ y := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hD0 : ((t) + 1) ^ 13 + (t) ^ 13 = b ^ 2 := by
    have hz : (t) ^ 2 + (t) = (b) := by
      linear_combination (1) * ht
    have hz4 : (b) ^ 4 = (b ^ 3 + b ^ 2 + b + 1) := by
      calc
        (b) ^ 4 = ((b) ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rfl
        _ = (b ^ 3 + b ^ 2 + b + 1) := by
          linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4]
    linear_combination (b + 1) * hb
  have hD1 : ((t + 1) + 1) ^ 13 + (t + 1) ^ 13 = b ^ 2 := by
    change (((t) + 1) + 1) ^ 13 + ((t) + 1) ^ 13 = b ^ 2
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD0
  have hD2 : ((t + b ^ 4) + 1) ^ 13 + (t + b ^ 4) ^ 13 = b ^ 2 := by
    have hz : (t + b ^ 4) ^ 2 + (t + b ^ 4) = (b ^ 2 + 1) := by
      linear_combination (1) * ht + (2 * t + b ^ 4 - b ^ 3 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t - t - b ^ 2 - 1) * hchar
    have hz2 : (b ^ 2 + 1) ^ 2 = (b ^ 3 + b ^ 2 + b) := by
      linear_combination (1) * hb + (-b ^ 3 - b) * hchar
    have hz4 : (b ^ 2 + 1) ^ 4 = (b ^ 3 + 1) := by
      calc
        (b ^ 2 + 1) ^ 4 = ((b ^ 2 + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 3 + b ^ 2 + b) ^ 2 := by rw [hz2]
        _ = (b ^ 3 + 1) := by
          linear_combination (b ^ 2 + b + 1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 2 + b - 1) * hb + (b ^ 3 + b ^ 2 + b + 2) * hchar
  have hD3 : ((t + b ^ 4 + 1) + 1) ^ 13 + (t + b ^ 4 + 1) ^ 13 = b ^ 2 := by
    change (((t + b ^ 4) + 1) + 1) ^ 13 + ((t + b ^ 4) + 1) ^ 13 = b ^ 2
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD2
  have hD4 : ((b ^ 2 * t + b ^ 3) + 1) ^ 13 + (b ^ 2 * t + b ^ 3) ^ 13 = b ^ 2 := by
    have hz : (b ^ 2 * t + b ^ 3) ^ 2 + (b ^ 2 * t + b ^ 3) = (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) := by
      linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (b ^ 2 * t + t) * hchar
    have hz2 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2 = (b ^ 2 * t + b * t + t + b ^ 3 + 1) := by
      linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t - b * t + 2 * t + b ^ 3 + b + 2) * hb + (-b ^ 2 * t - t - b ^ 3 - 1) * hchar
    have hz4 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = (b ^ 3 * t + b * t + b ^ 3) := by
      calc
        (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = ((b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 2 * t + b * t + t + b ^ 3 + 1) ^ 2 := by rw [hz2]
        _ = (b ^ 3 * t + b * t + b ^ 3) := by
          linear_combination (b ^ 4 + 2 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t - t + b ^ 2 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t + t + b ^ 3) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 6 + b ^ 5 + 3 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 2 * b) * ht + (2 * b ^ 2 * t - 2 * b * t + 2 * t + b ^ 3 + 2 * b ^ 2 + 1) * hb + (-b ^ 2 * t + b * t + b ^ 3 - b ^ 2 + 1) * hchar
  have hD5 : ((b ^ 2 * t + b ^ 3 + 1) + 1) ^ 13 + (b ^ 2 * t + b ^ 3 + 1) ^ 13 = b ^ 2 := by
    change (((b ^ 2 * t + b ^ 3) + 1) + 1) ^ 13 + ((b ^ 2 * t + b ^ 3) + 1) ^ 13 = b ^ 2
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD4
  have h01 : (t) ≠ (t + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h02 : (t) ≠ (t + b ^ 4) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h03 : (t) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (-1) * hchar
  have h04 : (t) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h05 : (t) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (-b ^ 2 * t - b * t - t + b ^ 2 + b - 1) * hchar
  have h12 : (t + 1) ≠ (t + b ^ 4) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (b ^ 3 + b) * hchar
  have h13 : (t + 1) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h14 : (t + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (b ^ 2 + b) * hchar
  have h15 : (t + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h23 : (t + b ^ 4) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h24 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h25 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-2 * b ^ 2 * t - t - b ^ 3 - b - 2) * hchar
  have h34 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-b ^ 2 * t - t - b - 1) * hchar
  have h35 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h45 : (b ^ 2 * t + b ^ 3) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have hnot0 : (t) ∉ ({(t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h01, h02, h03, h04, h05⟩
  have hnot1 : (t + 1) ∉ ({(t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have hnot2 : (t + b ^ 4) ∉ ({(t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h23, h24, h25⟩
  have hnot3 : (t + b ^ 4 + 1) ∉ ({(b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, Set.ncard_insert_of_notMem hnot3, Set.ncard_pair h45]
  have hsub : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) ⊆ differenceFiber 13 1 (b ^ 2) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hD0
    · exact hD1
    · exact hD2
    · exact hD3
    · exact hD4
    · exact hD5
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_fifth_root_256 :
    ∃ b : GaloisField 2 8, b ≠ 1 ∧ b ^ 5 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdiv : 5 ∣ Nat.card (GaloisField 2 8)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 8 (by decide : (8 : ℕ) ≠ 0)]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 8)ˣ) 5 hdiv
  refine ⟨(u : GaloisField 2 8), ?_, ?_⟩
  · intro h
    have h1 : u = 1 := Units.ext h
    simp [h1] at hu
  · have h5 : u ^ 5 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 8)ˣ => (v : GaloisField 2 8)) h5
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem six_le_diffUnif_eight_thirteen : 6 ≤ diffUnif 8 13 := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact (kasami_six_fiber_certificate b t hb ht).trans
    (ncard_differenceFiber_le_diffUnif 8 13 1 (b ^ 2) one_ne_zero)

end MathFleet.W23.A401119
