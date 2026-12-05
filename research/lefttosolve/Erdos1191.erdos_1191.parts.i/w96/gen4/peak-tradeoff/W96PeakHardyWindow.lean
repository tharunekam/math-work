import Mathlib

/-! # A finite Hardy bound for the counting-function integral

On the integer cell [i,i+1] the integral of 1/x² is 1/(i(i+1)).
The bound for those exact weights holds for real increments of either sign.
It is the discrete Hardy estimate used for finite smoothed Sidon counts.
-/

namespace W96PeakHardyWindow

open Finset

private theorem one_step (n x y : ℝ) (hn : 1≤n) :
    (x+y)^2/(n*(n+1))+4*(x+y)^2/(2*n+1) ≤ 4*x^2/(2*n-1)+4*y^2 := by
  have np : 0<n := by linarith
  have plus : 0<n+1 := by linarith
  have large : 0<2*n+1 := by linarith
  have small : 0<2*n-1 := by linarith
  have weight : 2/n-(1/(n*(n+1))+4/(2*n+1))=1/(n*(n+1)*(2*n+1)) := by
    field_simp [ne_of_gt np,ne_of_gt plus,ne_of_gt large]
    <;> ring
  have bound : 1/(n*(n+1))+4/(2*n+1) ≤ 2/n := by
    linarith only [weight,show 0≤1/(n*(n+1)*(2*n+1)) by positivity]
  have remainder : 4*x^2/(2*n-1)+4*y^2-2/n*(x+y)^2 =
      2*(x-(2*n-1)*y)^2/(n*(2*n-1)) := by
    field_simp [ne_of_gt np,ne_of_gt small]
    <;> ring
  calc
    _ = (1/(n*(n+1))+4/(2*n+1))*(x+y)^2 := by ring
    _ ≤ 2/n*(x+y)^2 := mul_le_mul_of_nonneg_right bound (sq_nonneg _)
    _ ≤ _ := by
      linarith only [remainder,show 0≤2*(x-(2*n-1)*y)^2/(n*(2*n-1)) by positivity]

/-- The endpoint term remains on the left, with all cutoffs explicit. -/
theorem discrete_hardy_with_endpoint {f F : ℕ → ℝ} (zero : F 0=0)
    (step : ∀ k, F (k+1)=F k+f (k+1)) (K : ℕ) :
    (∑ i ∈ range K, F (i+1)^2/(((i:ℝ)+1)*((i:ℝ)+1+1)))+
      4*F K^2/(2*(K:ℝ)+1) ≤ 4*∑ i ∈ range K, f (i+1)^2 := by
  induction K with
  | zero => simp [zero]
  | succ k ih =>
    have next := one_step ((k:ℝ)+1) (F k) (f (k+1)) (le_add_of_nonneg_left (Nat.cast_nonneg k))
    rw [show 2*((k:ℝ)+1)-1=2*(k:ℝ)+1 by ring] at next
    simp only [sum_range_succ,Nat.cast_succ,step k]
    linarith only [ih,next]

end W96PeakHardyWindow
