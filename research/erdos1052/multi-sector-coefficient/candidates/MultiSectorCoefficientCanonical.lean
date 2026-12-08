import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MultiSectorCoefficientCanonical

open Polynomial

/-- The actual cyclotomic value, normalized by its leading power, for every
index whose totient is at most 1000. -/
theorem canonical_envelope {A : ℝ} (n : ℕ) (hA : 1000 < A) (hm : n.totient ≤ 1000) :
    1 - 1000 / A ≤ (cyclotomic n ℝ).eval A / A ^ n.totient ∧
    (cyclotomic n ℝ).eval A / A ^ n.totient ≤ 1 / (1 - 1000 / A) := by
  have hpos : 0 < A := by linarith
  have hone : 1 < A := by linarith
  have ht : 0 ≤ A⁻¹ := (inv_pos.mpr hpos).le
  have hsmall : 1000 * A⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one₀ hpos).mpr hA
  have hminus : 0 ≤ 1 - A⁻¹ := by linarith
  have hplus : 0 ≤ 1 + A⁻¹ := by linarith
  have hcast : (n.totient : ℝ) ≤ 1000 := by exact_mod_cast hm
  have hscale := mul_le_mul_of_nonneg_right hcast ht
  have hbernoulli : 1 - (n.totient : ℝ) * A⁻¹ ≤ (1 - A⁻¹) ^ n.totient := by
    simpa only [sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (show -(2 : ℝ) ≤ -A⁻¹ by linarith) n.totient)
  have hleft : 1 - 1000 / A ≤ (1 - A⁻¹) ^ n.totient := by
    rw [div_eq_mul_inv]
    exact le_trans (sub_le_sub_left hscale 1) hbernoulli
  have hden : 0 ≤ A ^ n.totient := pow_nonneg hpos.le _
  have hlo : (1 - A⁻¹) ^ n.totient ≤ (cyclotomic n ℝ).eval A / A ^ n.totient := by
    have h := div_le_div_of_nonneg_right (sub_one_pow_totient_le_cyclotomic_eval hone n) hden
    simpa only [← div_pow, sub_div, div_self hpos.ne', one_div] using h
  have hhi : (cyclotomic n ℝ).eval A / A ^ n.totient ≤ (1 + A⁻¹) ^ n.totient := by
    have h := div_le_div_of_nonneg_right (cyclotomic_eval_le_add_one_pow_totient hone n) hden
    simpa only [← div_pow, add_div, div_self hpos.ne', one_div] using h
  have hpair : (1 - A⁻¹) * (1 + A⁻¹) ≤ 1 := by nlinarith [sq_nonneg A⁻¹]
  have hpow : (1 - A⁻¹) ^ n.totient * (1 + A⁻¹) ^ n.totient ≤ 1 := by
    simpa only [mul_pow, one_pow] using
      (pow_le_pow_left₀ (mul_nonneg hminus hplus) hpair n.totient)
  have hbase : 0 < 1 - 1000 / A := by
    rw [div_eq_mul_inv]
    linarith
  refine ⟨le_trans hleft hlo, (le_div_iff₀' hbase).mpr ?_⟩
  exact le_trans (mul_le_mul hleft hhi (div_nonneg (cyclotomic_pos' n hone).le hden)
    (pow_nonneg hminus _)) hpow

theorem even_index_envelope {A : ℝ} (j : ℕ) (hA : 1000 < A) (hm : (2 * j).totient ≤ 1000) :
    1 - 1000 / A ≤ (cyclotomic (2 * j) ℝ).eval A / A ^ (2 * j).totient ∧
    (cyclotomic (2 * j) ℝ).eval A / A ^ (2 * j).totient ≤ 1 / (1 - 1000 / A) :=
  canonical_envelope _ hA hm

#print axioms canonical_envelope
#print axioms even_index_envelope

end MultiSectorCoefficientCanonical

