import GhostBoardMoments

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace WastlundGhostTiltMoment

open WastlundExponentialBoard WastlundGhostBoardMoments

/-- Every tilt below the unit exponential rate lies in the interior of the
domain of the board sum's moment generating function. -/
theorem board_mem_interior (m n : ℕ) {t : ℝ} (ht : t < 1) :
    t ∈ interior (integrableExpSet boardTotal (boardLaw m n)) := by
  have hs : Iio (1 : ℝ) ⊆ integrableExpSet boardTotal (boardLaw m n) := by
    intro u hu
    exact board_exp_integrable m n hu
  exact interior_maximal hs isOpen_Iio (Set.mem_Iio.mpr ht)

/-- Absolute polynomial moments stay integrable after tilting the board sum. -/
theorem tilted_abs_pow_integrable (m n p : ℕ) {t : ℝ} (ht : t < 1) :
    Integrable (fun a => |boardTotal a| ^ p * Real.exp (t * boardTotal a))
      (boardLaw m n) :=
  integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet (board_mem_interior m n ht) p

end WastlundGhostTiltMoment
