import ExponentialBoard

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostBoardMoments

open WastlundExponentialBoard

/-- Sum of the ordinary entries used as the ghost cutoff. -/
def boardTotal {m n : ℕ} (a : Fin m → Fin n → ℝ) : ℝ := ∑ i, ∑ j, a i j

/-- The density times the exponential moment integrand is `exp ((t - 1) * x)`. -/
theorem axis_exp_integrable {t : ℝ} (ht : t < 1) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (expMeasure 1) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) := by fun_prop
  rw [unitExponentialDensity, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have heq : (fun x : ℝ => (ENNReal.ofReal (Real.exp (-x))).toReal • Real.exp (t * x)) =
      fun x : ℝ => Real.exp ((t - 1) * x) := by
    funext x
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_Ioi (sub_neg.mpr ht) 0)

/-- The two independent finite products preserve every exponent `t < 1`. -/
theorem board_exp_integrable (m n : ℕ) {t : ℝ} (ht : t < 1) :
    Integrable (fun a => Real.exp (t * boardTotal a)) (boardLaw m n) := by
  classical
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hr : Integrable (fun r : Fin n → ℝ => ∏ j, Real.exp (t * r j)) (rowLaw n) :=
    Integrable.fintype_prod (fun _ : Fin n => axis_exp_integrable ht)
  have hb : Integrable (fun a : Fin m → Fin n → ℝ => ∏ i, ∏ j, Real.exp (t * a i j))
      (boardLaw m n) := Integrable.fintype_prod (fun _ : Fin m => hr)
  simpa only [boardTotal, Finset.mul_sum, Real.exp_sum] using hb

/-- Every natural moment of the ordinary board sum is finite, including for an empty board. -/
theorem board_pow_integrable (m n p : ℕ) :
    Integrable (fun a => boardTotal a ^ p) (boardLaw m n) := by
  apply integrable_pow_of_mem_interior_integrableExpSet _ p
  have hs : Iio (1 : ℝ) ⊆ integrableExpSet boardTotal (boardLaw m n) := by
    intro t ht
    exact board_exp_integrable m n ht
  exact interior_maximal hs isOpen_Iio (Set.mem_Iio.mpr (show (0 : ℝ) < 1 by norm_num))

end WastlundGhostBoardMoments
