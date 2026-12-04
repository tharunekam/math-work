import Mathlib

/-!
# Exact algebraic regions for bipartite fractional-half constructions

These are conditional support lemmas for the Vega13 H2 search, not a proof
that the regions cover every allowed weight vector.
-/

namespace MathFleet.Vega13.Geometry

theorem unbalanced_bipartite_cap
    (S u A B : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hu : S ≤ 5 * u) (hA : S ≤ 5 * A)
    (hmass : 2 * (u + A + B) = S) :
    50 * A * B ≤ S ^ 2 := by
  have hB10 : 10 * B ≤ S := by linarith
  have hB5 : 5 * B ≤ S := by linarith
  have hp : 0 ≤ (S - 10 * B) * (S - 5 * B) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ 10 * B * (5 * u - S) := by positivity
  have hAeq : A = S / 2 - u - B := by linarith
  have identity : S ^ 2 - 50 * A * B =
      (S - 10 * B) * (S - 5 * B) + 10 * B * (5 * u - S) := by
    rw [hAeq]
    ring
  linarith

theorem skew_crown_ratio
    (X Y z : ℝ) (hz : 0 ≤ z) (_hY : 0 ≤ Y)
    (hsum : X + Y = z) (hskew : 2 * z ≤ 3 * X) :
    9 * (2 * X * Y) ≤ 4 * z ^ 2 := by
  have hY3 : 3 * Y ≤ z := by linarith
  have hp : 0 ≤ (z - 3 * Y) * (2 * z - 3 * Y) :=
    mul_nonneg (by linarith) (by linarith)
  have hXeq : X = z - Y := by linarith
  have identity : 2 * z ^ 2 - 9 * X * Y =
      (z - 3 * Y) * (2 * z - 3 * Y) := by rw [hXeq]; ring
  linarith

theorem missing_pair_crown_ratio
    (X Y z a b : ℝ) (hz : 0 ≤ z) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hsum : X + Y = z) (ha6 : z ≤ 6 * a) (hb6 : z ≤ 6 * b) :
    9 * (2 * (X * Y - a * b)) ≤ 4 * z ^ 2 := by
  have hp : 0 ≤ (6 * a - z) * (6 * b - z) :=
    mul_nonneg (by linarith) (by linarith)
  have haq : 0 ≤ z * (6 * a - z) := mul_nonneg hz (by linarith)
  have hbq : 0 ≤ z * (6 * b - z) := mul_nonneg hz (by linarith)
  have hprod : z ^ 2 ≤ 36 * a * b := by nlinarith
  have hsq := sq_nonneg (X - Y)
  nlinarith [sq_nonneg z]

theorem scaled_four_ninths_cap
    (u z q : ℝ) (hu : (1 / 5 : ℝ) ≤ u) (huUpper : u ≤ 1 / 2)
    (henergy : 9 * q ≤ 4 * z ^ 2) :
    25 * (1 / 2 - u) ^ 2 * q ≤ z ^ 2 := by
  have hgap : 0 ≤ (1 / 2 : ℝ) - u := by linarith
  have hgapUpper : (1 / 2 : ℝ) - u ≤ 3 / 10 := by linarith
  have hgapSq : ((1 / 2 : ℝ) - u) ^ 2 ≤ 9 / 100 := by nlinarith
  have hq : q ≤ (4 / 9 : ℝ) * z ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg ((1 / 2 : ℝ) - u))
  have hlast := mul_le_mul_of_nonneg_right hgapSq (show 0 ≤ (4 / 9 : ℝ) * z ^ 2 by positivity)
  nlinarith

#print axioms unbalanced_bipartite_cap
#print axioms skew_crown_ratio
#print axioms missing_pair_crown_ratio
#print axioms scaled_four_ninths_cap

end MathFleet.Vega13.Geometry
