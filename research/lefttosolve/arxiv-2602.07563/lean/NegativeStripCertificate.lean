import Mathlib

/-! Scalar estimates in the negative-real variational test for the matching MGF. -/

open MeasureTheory Set

namespace WastlundNegativeStrip

/-- Optimize the Bernoulli variance under a positive additive denominator. -/
theorem binary_envelope (ell mass total : ℝ) (he : 0 < ell)
    (hm : 0 ≤ mass) (ht : 0 < total) :
    mass * (total - mass) / (total * (ell + mass)^2) ≤
      total / (4 * ell * (ell + total)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [sq_nonneg (ell * total - (total + 2 * ell) * mass)]

noncomputable def density (t : ℝ) : ℝ :=
  t * (41 + 25*t)^2 / (24 * (1 + 5*t) * (6 - 5*t) * (1 + 11*t))

def rationalCell (n : ℕ) : ℚ :=
  let l := (n : ℚ) / 64
  let r := ((n : ℚ) + 1) / 64
  r * (41 + 25*r)^2 / (24 * (1 + 5*l) * (6 - 5*r) * (1 + 11*l))

def upperSum : ℕ → ℚ
  | 0 => 0
  | n + 1 => upperSum n + rationalCell n / 64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rational_certificate : upperSum 64 < 978 / 1000 := by
  norm_num [upperSum, rationalCell]

/-- Each rational rectangle bounds the entire integrand on its cell. -/
theorem density_le_box (l t r : ℝ) (hl : 0 ≤ l) (hlt : l ≤ t)
    (htr : t ≤ r) (hr : r ≤ 1) :
    density t ≤ r * (41 + 25*r)^2 /
      (24 * (1 + 5*l) * (6 - 5*r) * (1 + 11*l)) := by
  have ht : 0 ≤ t := le_trans hl hlt
  have hr0 : 0 ≤ r := le_trans ht htr
  have ht6 : 0 < 6-5*t := by linarith
  have hr6 : 0 < 6-5*r := by linarith
  have hnum : t * (41+25*t)^2 ≤ r * (41+25*r)^2 := by gcongr
  have hden : 24 * (1+5*l) * (6-5*r) * (1+11*l) ≤
      24 * (1+5*t) * (6-5*t) * (1+11*t) := by gcongr
  unfold density
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact le_trans (mul_le_mul_of_nonneg_right hnum (by positivity))
    (mul_le_mul_of_nonneg_left hden (by positivity))

private noncomputable def edge (n : ℕ) : ℝ := (n : ℝ) / 64

private theorem integrable_segment (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : IntervalIntegrable density volume l r := by
  apply ContinuousOn.intervalIntegrable_of_Icc hlr
  unfold density
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  have ht0 : 0 ≤ t := le_trans hl ht.1
  have ht6 : 0 < 6-5*t := by linarith [ht.2]
  positivity

private theorem integral_prefix (n : ℕ) (hn : n ≤ 64) :
    (∫ t in 0..edge n, density t) ≤ (upperSum n : ℝ) := by
  induction n with
  | zero => simp [edge, upperSum]
  | succ n ih =>
    have hn' : n ≤ 64 := by omega
    have hl : 0 ≤ edge n := by unfold edge; positivity
    have hstep : edge (n+1) = edge n + 1/64 := by simp [edge]; ring
    have hlr : edge n ≤ edge (n+1) := by rw [hstep]; linarith
    have hcast : ((n+1 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast hn
    have hr : edge (n+1) ≤ 1 := by unfold edge; linarith
    have hc : ∀ t ∈ Icc (edge n) (edge (n+1)), density t ≤ (rationalCell n : ℝ) := by
      intro t ht
      have H := density_le_box (edge n) t (edge (n+1)) hl ht.1 ht.2 hr
      simpa [rationalCell, edge] using H
    have hI := intervalIntegral.integral_mono_on hlr
      (integrable_segment _ _ hl hlr hr)
      (intervalIntegrable_const (μ := volume) (c := (rationalCell n : ℝ))) hc
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (integrable_segment 0 (edge n) (le_refl 0) hl (le_trans hlr hr))
      (integrable_segment _ _ hl hlr hr)
    rw [← hadd]
    unfold upperSum
    push_cast
    have width : edge (n+1) - edge n = 1/64 := by rw [hstep]; ring
    rw [width] at hI
    linarith [ih hn']

/-- The full worst-case Fisher integral for dimensions at least six fifths of rank. -/
theorem six_fifths_integral : (∫ t in (0 : ℝ)..1, density t) < 978 / 1000 := by
  have hu := integral_prefix 64 (le_refl 64)
  have hv : (upperSum 64 : ℝ) < ((978 / 1000 : ℚ) : ℝ) := by
    exact_mod_cast rational_certificate
  push_cast at hv
  norm_num [edge] at hu
  exact lt_of_le_of_lt hu hv

end WastlundNegativeStrip
