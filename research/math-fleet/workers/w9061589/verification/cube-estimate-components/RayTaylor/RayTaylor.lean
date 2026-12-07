import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Tactic

namespace W589
open Set MeasureTheory
open scoped ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]

/-- Taylor's order-one formula reflected along the segment.  The weight vanishes at
    the endpoint based at `y`, precisely where cube homotheties become singular. -/
theorem backward_taylor {w : E → F} (hw : ContDiff ℝ ∞ w) (y z : E) :
    w y = w z + fderiv ℝ w z (y - z) +
      ∫ t : ℝ in 0..1, t • iteratedFDeriv ℝ 2 w (y + t • (z - y)) (fun _ => y - z) := by
  let d := y - z
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (f := w) (x := z) (y := d) (n := 1)
    (fun t _ => (contDiff_infty.1 hw 2).contDiffAt)
  have hend : z + d = y := by dsimp [d]; abel
  have hline (t : ℝ) : z + (1-t) • d = y + t • (z-y) := by dsimp [d]; module
  let g := fun t : ℝ => t • iteratedFDeriv ℝ 2 w (y + t • (z - y)) (fun _ => d)
  have hrefl : (∫ t : ℝ in 0..1, g (1 - t)) = ∫ t : ℝ in 0..1, g t := by
    simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) g 1)
  simp only [hend, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, pow_one] at h
  apply h.trans
  congr 1
  rw [← hrefl]
  apply intervalIntegral.integral_congr
  intro t _
  change (1 - t) • iteratedFDeriv ℝ 2 w (z + t • d) (fun _ => d) =
    (1 - t) • iteratedFDeriv ℝ 2 w (y + (1 - t) • (z-y)) (fun _ => d)
  rw [← hline (1-t)]
  ring_nf

end
end W589

#print axioms W589.backward_taylor
