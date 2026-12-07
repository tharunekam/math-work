import WilsonGrowingPatch
import WilsonMeanActionRate

namespace W9061591.WilsonFreeEnergy
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonQuantization MeasureTheory Set Filter
open scoped Topology

theorem log_budget_bounds_mean (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (β : ℕ → ℝ) (run : Tendsto β atTop atTop)
    (l : ℕ → ℕ+) (m : ℕ → ℕ)
    (budget : Tendsto (fun n => (m n : ℝ)*(1+Real.log (5*β n))/β n) atTop (𝓝 0)) :
    Tendsto (fun n => (m n : ℝ)*averageAction (l n) (β n) haar) atTop (𝓝 0) := by
  let D := ((g.n+1 : ℕ) : ℝ)
  let A := 4*D + (4/3:ℝ)*D^2
  have posD : 0 ≤ D := by dsimp [D]; positivity
  apply squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (averageAction_nonneg _ _ _))
  · filter_upwards [run.eventually (eventually_ge_atTop (1:ℝ))] with n hn
    have pos : 0 < β n := by linarith
    have logpos : 0 ≤ Real.log (5*β n) := Real.log_nonneg (by linarith)
    have scalar : 4*D+(4/3:ℝ)*D^2*Real.log (5*β n) ≤ A*(1+Real.log (5*β n)) := by
      dsimp only [A]
      nlinarith only [mul_nonneg posD logpos,sq_nonneg D]
    have cap := (mean_action_rate g haar (l n) (β n) hn).trans (div_le_div_of_nonneg_right scalar pos.le)
    calc
      _ ≤ (m n : ℝ)*(A*(1+Real.log (5*β n))/β n) := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)
      _ = A*((m n : ℝ)*(1+Real.log (5*β n))/β n) := by ring
  · simpa only [mul_zero] using budget.const_mul A

theorem growing_patch_log_budget (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {O : Set g.image} (openO : IsOpen O) (oneO : 1 ∈ O)
    (outside : Oᶜ.Nonempty) (β : ℕ → ℝ) (run : Tendsto β atTop atTop)
    (l : ℕ → ℕ+) (m : ℕ → ℕ) (x : (n : ℕ) → Fin (m n) → Site (l n)) (d : (n : ℕ) → Fin (m n) → Directions)
    (budget : Tendsto (fun n => (m n : ℝ)*(1+Real.log (5*β n))/β n) atTop (𝓝 0)) :
    Tendsto (fun n => (wilsonLaw g (l n) (β n) haar).real
      {U | ∃ i, plaquette U (x n i) (d n i).val.1 (d n i).val.2 ∉ O}) atTop (𝓝 0) :=
  growing_patch_flatness g haar openO oneO outside β l m x d (log_budget_bounds_mean g haar β run l m budget)

end W9061591.WilsonFreeEnergy
