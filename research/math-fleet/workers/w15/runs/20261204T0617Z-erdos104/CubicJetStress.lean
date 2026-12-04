import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# A thirteen-row certificate for the integer cubic jet equations

For a triple (a,b,c), its affine annihilator has weights (b-c,c-a,a-b).
The thirteen zero-sum triples below have labels between -5 and 5. Their integer
stress cancels the H and B columns and leaves the displayed functional of D.
For the explicit profile D(j)=(25+j²)√(25+j²), directed rational square-root
bounds give a strictly positive value for that functional.

Source of the triples and weights: coordination/jet-stress-witness.json.
The conclusions concern the specified finite algebraic system.
-/

namespace CubicJetStress

/-- Affine annihilator of a three-point row, applied to a real column F. -/
noncomputable def affineRow (F : ℤ → ℝ) (a b c : ℤ) : ℝ :=
  ((b : ℝ) - c) * F a + ((c : ℝ) - a) * F b + ((a : ℝ) - b) * F c

/-- The common cubic slope for the labels a,b and c=−a−b. -/
noncomputable def moment (a b : ℤ) : ℝ := (a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2

/-- The row obtained after eliminating the two affine center variables. -/
noncomputable def jetRow (H B D : ℤ → ℝ) (a b c : ℤ) : ℝ :=
  affineRow H a b c + moment a b * affineRow B a b c +
    moment a b ^ 2 * affineRow D a b c

/-- The surviving eleven coefficients of the D column. -/
noncomputable def weightedD (D : ℤ → ℝ) : ℝ :=
  -120 * D (-5) + 1200 * D (-4) - 5400 * D (-3) + 14400 * D (-2) -
    25200 * D (-1) + 30240 * D 0 - 25200 * D 1 + 14400 * D 2 -
    5400 * D 3 + 1200 * D 4 - 120 * D 5

set_option maxHeartbeats 1000000 in
/-- Exact elimination of H and B on the thirteen witness rows. -/
theorem thirteen_row_stress (H B D : ℤ → ℝ)
    (h01 : jetRow H B D (-5) 0 5 = 0)
    (h02 : jetRow H B D (-5) 1 4 = 0)
    (h03 : jetRow H B D (-5) 2 3 = 0)
    (h04 : jetRow H B D (-4) (-1) 5 = 0)
    (h05 : jetRow H B D (-4) 0 4 = 0)
    (h06 : jetRow H B D (-4) 1 3 = 0)
    (h07 : jetRow H B D (-3) (-2) 5 = 0)
    (h08 : jetRow H B D (-3) (-1) 4 = 0)
    (h09 : jetRow H B D (-3) 0 3 = 0)
    (h10 : jetRow H B D (-3) 1 2 = 0)
    (h11 : jetRow H B D (-2) (-1) 3 = 0)
    (h12 : jetRow H B D (-2) 0 2 = 0)
    (h13 : jetRow H B D (-1) 0 1 = 0)
    : weightedD D = 0 := by
  norm_num [jetRow, affineRow, moment] at h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13
  unfold weightedD
  linear_combination h01 - 5 * h02 + 10 * h03 - 5 * h04 + 20 * h05 -
    25 * h06 + 10 * h07 - 25 * h08 - 15 * h09 + 100 * h10 +
    100 * h11 - 160 * h12 + 280 * h13

/-- An explicit lower bound obtained by squaring rational endpoints with
common denominator 10⁶. The lower bound is 22.152 in decimal notation. -/
theorem radical_residual_gt :
    (2769 / 125 : ℝ) < 3780000 - 60000 * Real.sqrt 2 - 1310400 * Real.sqrt 26 +
      835200 * Real.sqrt 29 - 367200 * Real.sqrt 34 + 98400 * Real.sqrt 41 := by
  have h2 : Real.sqrt 2 < (1414214 / 1000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h26 : Real.sqrt 26 < (5099020 / 1000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h29 : (5385164 / 1000000 : ℝ) < Real.sqrt 29 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h34 : Real.sqrt 34 < (5830952 / 1000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h41 : (6403124 / 1000000 : ℝ) < Real.sqrt 41 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [h2, h26, h29, h34, h41]

/-- The radial profile after rescaling the labels by five and the column by 125. -/
noncomputable def scaledRadial (j : ℤ) : ℝ :=
  (25 + (j : ℝ) ^ 2) * Real.sqrt (25 + (j : ℝ) ^ 2)

/-- Exact identification of the finite stress with the signed radical residual. -/
theorem weighted_scaled_radial_eq :
    weightedD scaledRadial = 3780000 - 60000 * Real.sqrt 2 - 1310400 * Real.sqrt 26 +
      835200 * Real.sqrt 29 - 367200 * Real.sqrt 34 + 98400 * Real.sqrt 41 := by
  have h50 : Real.sqrt 50 = 5 * Real.sqrt 2 := by
    calc
      Real.sqrt 50 = Real.sqrt (25 * 2) := by norm_num
      _ = Real.sqrt 25 * Real.sqrt 2 := Real.sqrt_mul (by norm_num) _
      _ = 5 * Real.sqrt 2 := by norm_num
  calc
    weightedD scaledRadial = 3780000 - 12000 * Real.sqrt 50 - 1310400 * Real.sqrt 26 +
        835200 * Real.sqrt 29 - 367200 * Real.sqrt 34 + 98400 * Real.sqrt 41 := by
      norm_num [weightedD, scaledRadial]
      ring
    _ = _ := by rw [h50]; ring

/-- The prescribed radial D column gives strictly positive stress. -/
theorem weighted_scaled_radial_pos : 0 < weightedD scaledRadial := by
  rw [weighted_scaled_radial_eq]
  exact lt_trans (by norm_num : (0 : ℝ) < 2769 / 125) radical_residual_gt

/-- No real H,B columns solve every distinct, increasing, zero-sum row on
these eleven labels for the explicit scaled radial D column. -/
theorem no_scaled_radial_solution (H B : ℤ → ℝ) :
    ¬ (∀ a b c : ℤ, -5 ≤ a → a < b → b < c → c ≤ 5 → a + b + c = 0 →
      jetRow H B scaledRadial a b c = 0) := by
  intro hall
  apply (ne_of_gt weighted_scaled_radial_pos)
  apply thirteen_row_stress H B scaledRadial
  all_goals apply hall <;> decide

end CubicJetStress

#print axioms CubicJetStress.thirteen_row_stress
#print axioms CubicJetStress.radical_residual_gt
#print axioms CubicJetStress.weighted_scaled_radial_eq
#print axioms CubicJetStress.weighted_scaled_radial_pos
#print axioms CubicJetStress.no_scaled_radial_solution
