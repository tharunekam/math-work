import WilsonPartitionLower

noncomputable section
namespace W9061591.WilsonCharacter

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy
open scoped BigOperators

/-- The full normalized complex trace of the fundamental unitary representation. -/
def normalized {g : GaugeGroup} (a : g.image) : ℂ :=
  a.val.val.trace / ((((g.n+1 : ℕ) : ℝ)) : ℂ)

theorem normalized_continuous (g : GaugeGroup) : Continuous (@normalized g) :=
  ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace).div_const _

theorem normalized_bound {g : GaugeGroup} (a : g.image) : ‖normalized a‖ ≤ 1 := by
  let D := ((g.n+1 : ℕ) : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  change ‖a.val.val.trace / (D : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD.le]
  apply (div_le_iff₀ hD).mpr
  calc
    ‖a.val.val.trace‖ ≤ ∑ i, ‖a.val.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (g.n+1), (1:ℝ) :=
      Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary a.val.property i i
    _ = 1 * D := by simp [D]

theorem normalized_control {g : GaugeGroup} (a : g.image) :
    ‖normalized a - 1‖^2 ≤ 2 * action a := by
  let z := normalized a
  have unit : ‖z‖^2 ≤ 1 := by
    calc
      _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg z) (normalized_bound a) 2
      _ = _ := by norm_num
  have identity : ‖z-1‖^2 = ‖z‖^2 + 1 - 2*z.re := by
    calc
      _ = Complex.normSq (z-1) := (Complex.normSq_eq_norm_sq _).symm
      _ = Complex.normSq z + Complex.normSq 1 - 2*(z * star (1:ℂ)).re := Complex.normSq_sub _ _
      _ = _ := by simp [Complex.normSq_eq_norm_sq]
  have hz : 1 - z.re = action a := by simp only [z, normalized, Complex.div_ofReal_re, action]
  change ‖z-1‖^2 ≤ _
  linarith only [identity,unit,hz]

end W9061591.WilsonCharacter
end
