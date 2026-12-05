import HarmonicWeights
import Mathlib.RingTheory.PowerSeries.Basic

/-! The ordinary square of the nonnegative rational weights is harmonic in every degree. -/

open PowerSeries
open scoped PowerSeries

namespace Erdos66Certificates.HarmonicWeights

private noncomputable def D : ℚ⟦X⟧ := mk drop
private noncomputable def B : ℚ⟦X⟧ := mk beta
private noncomputable def W : ℚ⟦X⟧ := mk weight
private noncomputable def R : ℚ⟦X⟧ := mk fun n => ((n : ℚ)+1)⁻¹
private noncomputable def T : ℚ⟦X⟧ := mk fun n => harmonic (n+1)

private theorem drop_series : D+D = B + X*(D*D) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    norm_num [map_add, coeff_zero_X_mul, D, B, coeff_mk, drop_zero, beta]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, coeff_mul, D, B, coeff_mk]
    simpa only [two_mul, convolution] using drop_rec n

private theorem weight_difference : (1-X)*W = 1-X*D := by
  rw [sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [W, weight_zero, coeff_zero_X_mul]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, if_false,
      W, D, coeff_mk]
    rw [weight_step]
    ring

private theorem harmonic_difference : (1-X)*T = R := by
  rw [sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => norm_num [T, R, coeff_zero_X_mul, harmonic_succ]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, T, R, coeff_mk]
    rw [harmonic_succ (n+1)]
    push_cast
    ring

private theorem reciprocal_difference : (1-X)*R = 1-X*B := by
  rw [sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => norm_num [R, coeff_zero_X_mul]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, if_false,
      R, B, coeff_mk]
    rw [beta_difference]
    push_cast
    ring

private theorem square_series : W*W = T := by
  have hx : (1-(X : ℚ⟦X⟧)) ≠ 0 := by
    intro h
    have he := congrArg (coeff (R := ℚ) 0) h
    norm_num at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  calc
    _ = ((1-X)*W)^2 := by ring
    _ = (1-X*D)^2 := congrArg (fun p : ℚ⟦X⟧ => p^2) weight_difference
    _ = 1-X*(D+D)+X^2*(D*D) := by ring
    _ = 1-X*B := by rw [drop_series]; ring
    _ = (1-X)*((1-X)*T) := by rw [harmonic_difference, reciprocal_difference]
    _ = _ := by ring

/-- All ordinary ordered convolution rows equal the shifted harmonic numbers. -/
theorem harmonic_square (n : ℕ) : convolution weight weight n = harmonic (n+1) := by
  have he := congrArg (coeff (R := ℚ) n) square_series
  simpa only [coeff_mul, W, T, coeff_mk, convolution] using he

theorem harmonic_unit_weights : ∃ p : ℕ → ℚ,
    Antitone p ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    ∀ n, convolution p p n = harmonic (n+1) :=
  ⟨weight, weight_antitone, weight_unit, harmonic_square⟩

end Erdos66Certificates.HarmonicWeights

#print axioms Erdos66Certificates.HarmonicWeights.harmonic_square
#print axioms Erdos66Certificates.HarmonicWeights.harmonic_unit_weights
