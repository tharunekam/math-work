import DifferenceDensityBudget

namespace DifferenceDensityProfile

open Finset
open scoped BigOperators
open DifferenceDensityBudget (cumulative)

/-- The discrete convolution with weights 1, 1/2, 1/4, ... has squared norm
at most four. The terminal square is an additional finite-sequence saving. -/
theorem squared_cumulative (w : ℕ → ℝ) (R : ℕ) :
    (∑ r ∈ range (R+1), (cumulative w r)^2) + (cumulative w R)^2 ≤
      4 * ∑ r ∈ range (R+1), (w r)^2 := by
  induction R with
  | zero =>
    simp only [Nat.zero_add, sum_range_one, cumulative]
    nlinarith [sq_nonneg (w 0)]
  | succ R ih =>
    rw [sum_range_succ _ (R+1), sum_range_succ _ (R+1), cumulative]
    nlinarith [sq_nonneg (cumulative w R - 2*w (R+1))]

/-- Lower mass estimates may include a discarded prefix. Their error enters
linearly in the target profile even when the actual cumulative count is large. -/
theorem profile_tangent (J h e : ℝ) (hh : 0 ≤ h) (hJ : h-e ≤ J) :
    h^2 - 2*(h*e) ≤ J^2 := by
  nlinarith [sq_nonneg (J-h), mul_nonneg hh (sub_nonneg.mpr hJ)]

theorem profile_energy (w h e : ℕ → ℝ) (R : ℕ)
    (positive : ∀ r ≤ R, 0 ≤ h r)
    (mass : ∀ r ≤ R, h r - e r ≤ cumulative w r) :
    (∑ r ∈ range (R+1), (h r)^2) - 2*(∑ r ∈ range (R+1), h r*e r) ≤
      4*(∑ r ∈ range (R+1), (w r)^2) := by
  have hh := sum_le_sum (s := range (R+1))
    (f := fun r => (h r)^2 - 2*(h r*e r)) (g := fun r => (cumulative w r)^2)
    (fun r hr => profile_tangent _ _ _ (positive r (Nat.le_of_lt_succ (mem_range.mp hr)))
      (mass r (Nat.le_of_lt_succ (mem_range.mp hr))))
  simp only [sum_sub_distrib, ← mul_sum] at hh
  linarith [squared_cumulative w R, sq_nonneg (cumulative w R)]

/-- Fourfold shells beyond the origin contain exactly three quarters as many
blocks as their upper endpoint. The shell and pair bounds give a local
positive-difference budget, including the cost of a truncated prefix. -/
theorem localized_difference_budget (w h e energy : ℕ → ℝ) (R : ℕ) (B D : ℝ)
    (positive : ∀ r ≤ R, 0 ≤ h r)
    (mass : ∀ r ≤ R, h r-e r ≤ cumulative w r)
    (shell : ∀ r ≤ R, 4*(w r)^2 ≤ 3*energy r)
    (pairs : (∑ r ∈ range (R+1), energy r) ≤ B+2*D) :
    ((∑ r ∈ range (R+1), (h r)^2) - 2*(∑ r ∈ range (R+1), h r*e r) - 3*B)/6 ≤ D := by
  have hs := sum_le_sum (s := range (R+1)) (f := fun r => 4*(w r)^2)
    (g := fun r => 3*energy r) (fun r hr => shell r (Nat.le_of_lt_succ (mem_range.mp hr)))
  simp only [← mul_sum] at hs
  linarith [profile_energy w h e R positive mass]

/-- Lower-sum comparison for the reciprocal at equally spaced positive points.
The logarithm is evaluated by telescoping log(t+u)-log(t) ≤ u/t. -/
theorem harmonic_log (B u : ℝ) (hB : 0 < B) (hu : 0 < u) (n : ℕ) :
    Real.log (B+(n:ℝ)*u)-Real.log B ≤ u*∑ i ∈ range n, 1/(B+(i:ℝ)*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 0 < B+(n:ℝ)*u := by positivity
    have hn : 0 < B+((n:ℝ)+1)*u := by positivity
    have step : Real.log (B+((n:ℝ)+1)*u)-Real.log (B+(n:ℝ)*u) ≤ u/(B+(n:ℝ)*u) := by
      rw [← Real.log_div hn.ne' hd.ne']
      calc
        _ ≤ (B+((n:ℝ)+1)*u)/(B+(n:ℝ)*u)-1 := Real.log_le_sub_one_of_pos (div_pos hn hd)
        _ = _ := by field_simp [hd.ne']; ring
    rw [Nat.cast_succ, sum_range_succ, mul_add]
    simp only [div_eq_mul_inv] at step ih ⊢
    linarith

end DifferenceDensityProfile
