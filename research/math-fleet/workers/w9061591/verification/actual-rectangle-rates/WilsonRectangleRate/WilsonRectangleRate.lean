import WilsonRectangleBoundary
import WilsonPatchLogRate
import WilsonRunningFlatness

noncomputable section
namespace W9061591.WilsonOrdered

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory Filter
open scoped Topology

theorem growing_rectangle_log_budget {g : GaugeGroup} (haar : Measure g.image)
    [IsProbabilityMeasure haar] (β : ℕ → ℝ) (run : Tendsto β atTop atTop)
    (l : ℕ → ℕ+) (x : (n : ℕ) → Site (l n)) (d : ℕ → Directions) (w h : ℕ → ℕ)
    (budget : Tendsto (fun n => ((w n : ℝ) * (h n : ℝ))^2 * (1 + Real.log (5 * β n)) / β n)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, length (rectangle (x n) (d n) (w n) (h n) U)^2
      ∂wilsonLaw g (l n) (β n) haar) atTop (𝓝 0) := by
  have reduced := log_budget_bounds_mean g haar β run l
    (fun n => (w n * h n)^2) (by simpa only [Nat.cast_pow, Nat.cast_mul] using budget)
  apply rectangle_mean_square_vanishes
  simpa only [Nat.cast_pow, Nat.cast_mul] using reduced

/-- The physical volume, location and orientation may vary with the mesh index. -/
theorem running_fixed_rectangle {g : GaugeGroup} {C : WilsonFamily g} (reg : WilsonRegularity C)
    (w h : ℕ) (volume : ℕ → ℕ) (x : (n : ℕ) → Site (C.period (volume n) * C.denominator n))
    (d : ℕ → Directions) :
    Tendsto (fun n => ∫ U, length (rectangle (x n) (d n) w h U)^2
      ∂wilsonLaw g (C.period (volume n) * C.denominator n) (C.beta n (volume n)) C.haar)
      atTop (𝓝 0) := by
  have := C.probability
  have := C.invariantHaar
  have run : Tendsto (fun n => C.beta n (volume n)) atTop atTop :=
    tendsto_atTop.2 fun a => (running_uniformly_large reg a).mono fun n hn => hn (volume n)
  have small := mean_action_tendsTo_zero g C.haar (fun n => C.period (volume n) * C.denominator n) run
  exact rectangle_mean_square_vanishes C.haar _ _ x d (fun _ => w) (fun _ => h)
    (by simpa only [mul_zero] using small.const_mul (((w : ℝ) * (h : ℝ))^2))

end W9061591.WilsonOrdered
end
