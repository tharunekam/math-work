import FractionalCompactness
import HarmonicSquare
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Rational logarithmic weights and a common real solution to every finite
dyadic envelope. No assumptions about an infinite supply of finite witnesses. -/

open Filter Finset
open scoped Topology

namespace Erdos66Certificates.HarmonicWeights

open Erdos66Certificates.Fractional (row row_error)

private theorem harmonic_log_bounds (n : ℕ) :
    Real.log ((n+1 : ℕ) : ℝ) ≤ (harmonic (n+1) : ℝ) ∧
    (harmonic (n+1) : ℝ) ≤ 1+Real.log ((n+1 : ℕ) : ℝ) := by
  have hm : harmonic n ≤ harmonic (n+1) := by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨(log_add_one_le_harmonic n).trans (by exact_mod_cast hm),
    harmonic_le_one_add_log (n+1)⟩

/-- A single decreasing rational weight function gives the ordinary logarithmic limit. -/
theorem rational_weight_limit :
    Tendsto (fun n : ℕ => (convolution weight weight n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => (2 : ℝ)/Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp he) ε hε, eventually_ge_atTop (2 : ℕ)] with n ht hn
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ := (zero_lt_one.trans hn₁)
  have hl := Real.log_pos hn₁
  obtain ⟨h₁,h₂⟩ := harmonic_log_bounds n
  have hlo : Real.log (n : ℝ) ≤ Real.log ((n+1 : ℕ) : ℝ) :=
    Real.log_le_log hn₀ (by push_cast; linarith)
  have hhi : Real.log ((n+1 : ℕ) : ℝ) ≤ Real.log (2*(n : ℝ)) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  rw [Real.log_mul (by norm_num) hn₀.ne'] at hhi
  have hlow : (1 : ℝ) ≤ (harmonic (n+1) : ℝ)/Real.log n :=
    (one_le_div hl).mpr (hlo.trans h₁)
  have habs : (2 : ℝ)/Real.log n < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)/Real.log n)] using ht
  rw [harmonic_square, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  apply lt_of_le_of_lt _ habs
  rw [div_sub_one hl.ne', div_le_div_iff_of_pos_right hl]
  linarith only [h₂, hhi, Real.log_two_lt_d9]

private noncomputable def cap (n : ℕ) : ℝ := min (weight n : ℝ) (4/7)

private theorem weight_bounds_real (i : ℕ) : 0 ≤ (weight i : ℝ) ∧ (weight i : ℝ) ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := weight_unit i
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem cap_bounds (i : ℕ) : 0 ≤ cap i ∧ cap i ≤ 1 := by
  unfold cap
  exact ⟨le_min (weight_bounds_real i).1 (by norm_num),
    (min_le_left _ _).trans (weight_bounds_real i).2⟩

private theorem cap_cost (n : ℕ) (hn : 2 ≤ n) :
    (∑ i ∈ range (n+1), |(weight i : ℝ)-cap i|) = 451/672 := by
  have h₁ : weight 1 = 3/4 := by decide +kernel
  have h₂ : weight 2 = 61/96 := by decide +kernel
  have h₃ : weight 3 = 217/384 := by decide +kernel
  have ht : (∑ i ∈ range 3, |(weight i : ℝ)-cap i|) =
      ∑ i ∈ range (n+1), |(weight i : ℝ)-cap i| := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    have hlarge : 3 ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
    have hsmall : weight i ≤ 4/7 := (weight_antitone hlarge).trans (by rw [h₃]; norm_num)
    have h' : (weight i : ℝ) ≤ 4/7 := by exact_mod_cast hsmall
    simp [cap, min_eq_left h']
  rw [← ht]
  norm_num [Finset.sum_range_succ, cap, weight_zero, h₁, h₂]

private theorem real_square (n : ℕ) :
    row (fun i => (weight i : ℝ)) n = (harmonic (n+1) : ℝ) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (harmonic_square n)
  simpa only [row, convolution, Rat.cast_sum, Rat.cast_mul] using h

private theorem calibration_pos : 0 < 2/Real.log 2 :=
  div_pos (by norm_num) (Real.log_pos (by norm_num))

private theorem calibration_lt : 2/Real.log 2 < 3 := by
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith only [Real.log_two_gt_d9]

noncomputable def scaled (i : ℕ) : ℝ := Real.sqrt (2/Real.log 2) * cap i

theorem scaled_unit (i : ℕ) : 0 ≤ scaled i ∧ scaled i ≤ 1 := by
  have hsq := Real.sq_sqrt calibration_pos.le
  have hpos := Real.sqrt_nonneg (2/Real.log 2)
  have h : Real.sqrt (2/Real.log 2) ≤ 7/4 := by nlinarith only [hsq, hpos, calibration_lt]
  unfold scaled
  constructor
  · exact mul_nonneg hpos (cap_bounds i).1
  · calc
      _ ≤ (7/4 : ℝ)*(4/7) := mul_le_mul h (min_le_right _ _) (cap_bounds i).1 (by norm_num)
      _ = 1 := by norm_num

private theorem scaled_square (n : ℕ) : row scaled n = (2/Real.log 2)*row cap n := by
  calc
    _ = (Real.sqrt (2/Real.log 2))^2 * row cap n := by
      unfold row scaled
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [Real.sq_sqrt calibration_pos.le]

/-- The five-unit error is inside the registered dyadic band at every n ≥ 64. -/
theorem scaled_dyadic (n : ℕ) (hn : 64 ≤ n) :
    2*(Nat.log 2 (n+1) : ℝ) - 5 ≤ row scaled n ∧
    row scaled n ≤ 2*(Nat.log 2 (n+1) : ℝ) + 5 := by
  let c := 2/Real.log 2
  have hc : 0 < c := calibration_pos
  have hc₃ : c < 3 := calibration_lt
  have cost := row_error (fun i => (weight i : ℝ)) cap weight_bounds_real cap_bounds n
  rw [cap_cost n (by omega), real_square] at cost
  have mono : row cap n ≤ row (fun i => (weight i : ℝ)) n := by
    unfold row
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (cap_bounds z.2).1 (weight_bounds_real z.1).1
  rw [real_square] at mono
  let x := Real.logb 2 ((n+1 : ℕ) : ℝ)
  have hxlo : (Nat.log 2 (n+1) : ℝ) ≤ x := Real.natLog_le_logb (n+1) 2
  have hxhi : x < (Nat.log 2 (n+1) : ℝ)+1 := by
    simpa only [Real.natFloor_logb_natCast] using
      Nat.lt_floor_add_one (Real.logb (2 : ℕ) ((n+1 : ℕ) : ℝ))
  have hcenter : c*Real.log ((n+1 : ℕ) : ℝ) = 2*x := by
    dsimp [c, x, Real.logb]
    ring
  obtain ⟨hlo,hhi⟩ := harmonic_log_bounds n
  have lower := mul_le_mul_of_nonneg_left hlo hc.le
  have upper := mul_le_mul_of_nonneg_left hhi hc.le
  rw [hcenter] at lower
  rw [mul_add, mul_one, hcenter] at upper
  have gap := mul_le_mul_of_nonneg_left (abs_le.mp cost).2 hc.le
  have mon := mul_le_mul_of_nonneg_left mono hc.le
  rw [scaled_square]
  change 2*(Nat.log 2 (n+1) : ℝ)-5 ≤ c*row cap n ∧ c*row cap n ≤ 2*(Nat.log 2 (n+1) : ℝ)+5
  constructor <;> nlinarith only [gap, mon, lower, upper, hxlo, hxhi, hc₃]

end Erdos66Certificates.HarmonicWeights

#print axioms Erdos66Certificates.HarmonicWeights.rational_weight_limit
#print axioms Erdos66Certificates.HarmonicWeights.scaled_unit
#print axioms Erdos66Certificates.HarmonicWeights.scaled_dyadic
