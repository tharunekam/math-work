import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A quantitative direction-coverage obstruction

These numerical lemmas combine the radial-direction budget with the
two-to-one nonzero unit-pair-sum bound. They are necessary conditions on
dense configurations, not a proof that such configurations do not exist.
The basic direction and pair-sum idea is attributed to site note 759244.
-/

namespace Erdos104Research

/-- Quadratically many circles require linearly many radial directions. -/
theorem direction_count_lower_of_dense_circles
    {n m d ε : ℝ} (hn : 0 < n)
    (hdense : ε * n ^ 2 ≤ m) (hinc : 3 * m ≤ n * d) :
    3 * ε * n ≤ d := by
  exact le_of_mul_le_mul_left (by nlinarith : n * (3 * ε * n) ≤ n * d) hn

/-- If at most `2n` non-antipodal ordered sums are covered, their density
among all direction pairs tends to zero along any dense circle family. -/
theorem covered_pair_density_obstruction
    {n m d k ε : ℝ} (hn : 0 < n) (hε : 0 ≤ ε)
    (hdense : ε * n ^ 2 ≤ m) (hinc : 3 * m ≤ n * d)
    (hcovered : k ≤ 2 * n) :
    9 * ε ^ 2 * n * k ≤ 2 * d ^ 2 := by
  have hdir := direction_count_lower_of_dense_circles hn hdense hinc
  have hdir0 : 0 ≤ 3 * ε * n := by positivity
  have hsq := mul_self_le_mul_self hdir0 hdir
  have hscale := mul_le_mul_of_nonneg_left hcovered
    (mul_nonneg (sq_nonneg ε) hn.le)
  nlinarith

/-- Positive pair-sum coverage density and positive quadratic circle density
force an explicit finite bound on the configuration size. -/
theorem size_bound_of_dense_circles_and_pair_coverage
    {n m d k ε δ : ℝ} (hn : 0 < n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hdense : ε * n ^ 2 ≤ m) (hinc : 3 * m ≤ n * d)
    (hcoverage : δ * d ^ 2 ≤ k) (hcovered : k ≤ 2 * n) :
    9 * δ * ε ^ 2 * n ≤ 2 := by
  have hdir := direction_count_lower_of_dense_circles hn hdense hinc
  have hdir0 : 0 ≤ 3 * ε * n := by positivity
  have hsq := mul_self_le_mul_self hdir0 hdir
  have hscale := mul_le_mul_of_nonneg_left hsq hδ
  exact le_of_mul_le_mul_left (by nlinarith : n * (9 * δ * ε ^ 2 * n) ≤ n * 2) hn

#print axioms direction_count_lower_of_dense_circles
#print axioms covered_pair_density_obstruction
#print axioms size_bound_of_dense_circles_and_pair_coverage

end Erdos104Research
