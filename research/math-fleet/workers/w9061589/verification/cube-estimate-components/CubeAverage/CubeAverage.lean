import CubeDefs
import ScalarWeight
import Mathlib.MeasureTheory.Integral.Prod

namespace W589
open Set MeasureTheory
noncomputable section

/-- Fubini converts a spatial average of Taylor remainders to the homothetic
    averages controlled by the Jacobian estimate. -/
theorem average_homothetic_rays {g : Space → ℝ} (hg : Continuous g) (y : Space) (K : ℝ)
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ z in cube, g (y + t • (z-y))) ≤ t ^ (-(9/5 : ℝ)) * K) :
    IntegrableOn (fun z => ∫ t : ℝ in 0..1, t * g (y + t • (z-y))) cube ∧
    (∫ z in cube, ∫ t : ℝ in 0..1, t * g (y + t • (z-y))) ≤ 5*K := by
  let F := fun p : ℝ × Space => p.1 * g (y + p.1 • (p.2-y))
  have hcont : Continuous F := by dsimp [F]; fun_prop
  have hclosed : IntegrableOn F (Icc (0:ℝ) 1 ×ˢ cube) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod cube_compact)
  have hprod : Integrable F ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict cube)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hclosed.mono_set (Set.prod_mono_left Ioc_subset_Icc_self)
  constructor
  · simpa only [IntegrableOn, F, intervalIntegral.integral_of_le zero_le_one] using hprod.integral_prod_right
  · have hswap : (∫ z in cube, ∫ t : ℝ in 0..1, t * g (y + t • (z-y))) =
        ∫ t : ℝ in 0..1, t * ∫ z in cube, g (y + t • (z-y)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      exact (integral_integral_swap (f := fun t z => F (t,z)) hprod).symm
    rw [hswap]
    apply weight_le _ _ _ hK
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    simpa only [IntegrableOn, F, MeasureTheory.integral_const_mul] using hprod.integral_prod_left

end
end W589
