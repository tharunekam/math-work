import Mathlib

/-!
Scalar implications for DIFFERENCE-BODY-TERMINAL-BOUND.md.
The difference-body perimeter, trigonometric and graph inputs are geometric
obligations, not proved here. Candidate source; requires native replay.
-/

namespace W57.DifferenceBodyBudget

noncomputable def cosineLower : ℝ :=
  1 - (737 / 1000 : ℝ)^2 / 2 + (737 / 1000 : ℝ)^4 / 24 -
    (737 / 1000 : ℝ)^6 / 720

theorem exact_constants :
    (147 / 100 : ℝ) * (501 / 1000) < 737 / 1000 ∧
    2 * cosineLower - 1 / 160 > 147 / 100 ∧
    147 / 200 + cosineLower - 1 / 320 > 147 / 100 := by
  norm_num [cosineLower]

theorem count_contradiction (D t : ℝ) (hD : 160 ≤ D)
    (hsmall : t ≤ (147 / 100 : ℝ) * D)
    (hbudget : (t - 1) / 2 + cosineLower * D ≤ t) : False := by
  have hpos : 0 < D := by linarith
  have hgap : (147 / 100 : ℝ) + 1 / 160 < 2 * cosineLower := by
    have h := exact_constants.2.1
    linarith
  have hm := mul_lt_mul_of_pos_right hgap hpos
  have hunit : (1 : ℝ) ≤ D / 160 := by linarith
  linarith

theorem protected_budget (D k p C : ℝ) (hD : 160 ≤ D)
    (hk : (147 / 100 : ℝ) * D - 1 ≤ k - 1)
    (hbudget : (k - 1) / 2 + cosineLower * D - C ≤ p) :
    (147 / 100 : ℝ) * D - C < p := by
  have hpos : 0 < D := by linarith
  have hgap : (147 / 100 : ℝ) < 147 / 200 + cosineLower - 1 / 320 :=
    exact_constants.2.2
  have hm := mul_lt_mul_of_pos_right hgap hpos
  have hunit : (1 / 2 : ℝ) ≤ D / 320 := by linarith
  linarith

theorem incident_matching_budget (r m : ℕ) (hcover : r ≤ 8 * m) :
    (r : ℝ) / 8 ≤ (m : ℝ) := by
  have h : (r : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hcover
  linarith

end W57.DifferenceBodyBudget
