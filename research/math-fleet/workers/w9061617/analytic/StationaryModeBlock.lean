import CriticalLine
import ShiftedDualDerivatives

/-!
Abel summation bounds an interior block of stationary frequencies. The common
finite Fresnel factor is independent of the individual frequency. Both the log
and the shifted-log inverse square-root curvatures decrease with frequency.
-/

namespace Fleet687.ClassicalPairs
open Finset

theorem shifted_amplitude_antitone {h u v : ℝ} (hu : 0<u) (uv : u ≤ v) :
    Real.sqrt (1/(v^2*Real.sqrt (h^2+4/v))) ≤
      Real.sqrt (1/(u^2*Real.sqrt (h^2+4/u))) := by
  have hv := hu.trans_le uv
  rw [curvature_weight hv,curvature_weight hu]
  apply Real.sqrt_le_sqrt
  change v^(-((3:ℝ)/2))*(4+h^2*v)^(-((1:ℝ)/2)) ≤ u^(-((3:ℝ)/2))*(4+h^2*u)^(-((1:ℝ)/2))
  have slope : 4+h^2*u ≤ 4+h^2*v := by gcongr
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hu uv (by norm_num))
    (Real.rpow_le_rpow_of_nonpos (by positivity) slope (by norm_num)) (by positivity) (by positivity)

theorem stationary_mode_block (J z : ℕ → ℂ) (w : ℕ → ℝ) {l r : ℕ} (lr : l ≤ r)
    {A : ℂ} {D B e : ℝ} (nonneg : ∀ n, l ≤ n → n ≤ r → 0 ≤ w n)
    (mono : ∀ n, l ≤ n → n<r → w (n+1) ≤ w n)
    (partialSums : ∀ n, l ≤ n → n ≤ r → ‖∑ j ∈ Icc l n, z j‖ ≤ D) (ca : ‖A‖ ≤ B)
    (approx : ∀ j ∈ Icc l r, ‖J j-A*((w j:ℂ)*z j)‖ ≤ e) :
    ‖∑ j ∈ Icc l r, J j‖ ≤ B*(w l*D)+((Icc l r).card:ℝ)*e := by
  have weighted := É.𝓼 w z lr nonneg mono partialSums
  have main : ‖A*(∑ j ∈ Icc l r, (w j:ℂ)*z j)‖ ≤ B*(w l*D) := by
    rw [norm_mul]
    exact mul_le_mul ca weighted (norm_nonneg _) (le_trans (norm_nonneg A) ca)
  have rem : ‖∑ j ∈ Icc l r, (J j-A*((w j:ℂ)*z j))‖ ≤ ((Icc l r).card:ℝ)*e := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum approx
  have split : (∑ j ∈ Icc l r, J j) =
      A*(∑ j ∈ Icc l r, (w j:ℂ)*z j)+(∑ j ∈ Icc l r,(J j-A*((w j:ℂ)*z j))) := by
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
    abel
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add main rem)

#print axioms shifted_amplitude_antitone
#print axioms stationary_mode_block
end Fleet687.ClassicalPairs
