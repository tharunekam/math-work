import CubeDefs
import RayTaylor

namespace W589
open Set MeasureTheory
open scoped ContDiff
noncomputable section

/-- The averaged Hessian needs only the scalar nonnegative kernel `t`. -/
theorem cube_ray_bound {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    {y z : Space} (hy : y ∈ cube) (hz : z ∈ cube) :
    ‖w y‖ ≤ ‖w z‖ + Real.sqrt 3 * ‖fderiv ℝ w z‖ +
      3 * ∫ t : ℝ in 0..1, t * ‖iteratedFDeriv ℝ 2 w (y + t • (z-y))‖ := by
  let d := y - z
  let A := fun t : ℝ => iteratedFDeriv ℝ 2 w (y + t • (z-y))
  have hc : Continuous A := ((contDiff_infty.1 hw 2).continuous_iteratedFDeriv').comp (by fun_prop)
  have he : Continuous (fun t : ℝ => A t (fun _ => d)) := hc.eval_const _
  have hn : Continuous (fun t : ℝ => ‖t • A t (fun _ => d)‖) :=
    (continuous_id.smul he).norm
  have hm : Continuous (fun t : ℝ => 3 * (t * ‖A t‖)) :=
    continuous_const.mul (continuous_id.mul hc.norm)
  have hrem : ‖∫ t : ℝ in 0..1, t • A t (fun _ => d)‖ ≤
      3 * ∫ t : ℝ in 0..1, t * ‖A t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one (hn.intervalIntegrable _ _) (hm.intervalIntegrable _ _)
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hl : ‖A t (fun _ => d)‖ ≤ ‖A t‖ * ‖d‖ ^ 2 := by
      simpa using (A t).le_opNorm (fun _ => d)
    have hd : ‖d‖ ^ 2 ≤ 3 := cube_diff_sq hz hy
    have hterm := hl.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg (A t)))
    calc
      _ ≤ t * (‖A t‖ * 3) := mul_le_mul_of_nonneg_left hterm ht.1
      _ = _ := by ring
  have hfirst : ‖fderiv ℝ w z d‖ ≤ Real.sqrt 3 * ‖fderiv ℝ w z‖ := by
    simpa only [mul_comm (Real.sqrt 3)] using ((fderiv ℝ w z).le_opNorm d).trans
      (mul_le_mul_of_nonneg_left (cube_diff_norm hz hy) (norm_nonneg _))
  calc
    ‖w y‖ = ‖w z + fderiv ℝ w z d + ∫ t : ℝ in 0..1, t • A t (fun _ => d)‖ :=
      congrArg norm (backward_taylor hw y z)
    _ ≤ (‖w z‖ + ‖fderiv ℝ w z d‖) + ‖∫ t : ℝ in 0..1, t • A t (fun _ => d)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ _ := add_le_add (add_le_add (le_refl _) hfirst) hrem

end
end W589
