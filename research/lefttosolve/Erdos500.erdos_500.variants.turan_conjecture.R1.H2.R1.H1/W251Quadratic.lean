import Mathlib

/-! # Rational weighted squares for the restricted tetrahedron certificate

The two forms are the matrices divided by 24 in Section 3 of Alexander Razborov,
On 3-Hypergraphs with Forbidden 4-Vertex Configurations (2010). -/

noncomputable section

namespace W251Quadratic

def firstForm (x1 x2 x3 x4 : ℝ) : ℝ :=
  (32 * x1 ^ 2 - 8 * x1 * x2 - 44 * x1 * x3 + 50 * x1 * x4 +
    16 * x2 ^ 2 + 2 * x2 * x3 - 26 * x2 * x4 +
    17 * x3 ^ 2 - 34 * x3 * x4 +
    27 * x4 ^ 2) / 24

theorem firstForm_eq_squares (x1 x2 x3 x4 : ℝ) :
    firstForm x1 x2 x3 x4 =
      ((1 : ℝ) / 768) * (32 * x1 - 4 * x2 - 22 * x3 + 25 * x4) ^ 2 +
      ((1 : ℝ) / 23808) * (124 * x2 - 14 * x3 - 79 * x4) ^ 2 +
      ((1 : ℝ) / 619008) * (208 * x3 - 115 * x4) ^ 2 +
      ((553 : ℝ) / 19968) * (x4) ^ 2 := by
  unfold firstForm
  ring

theorem firstForm_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ firstForm x1 x2 x3 x4 := by
  rw [firstForm_eq_squares]
  positivity

def secondForm (x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  (64 * x1 ^ 2 - 40 * x1 * x2 + 12 * x1 * x3 - 84 * x1 * x4 + 88 * x1 * x5 +
    40 * x2 ^ 2 + 50 * x2 * x3 - 82 * x2 * x4 - 38 * x2 * x5 +
    28 * x3 ^ 2 - 110 * x3 * x4 - 2 * x3 * x5 +
    131 * x4 ^ 2 - 36 * x4 * x5 +
    33 * x5 ^ 2) / 24

theorem secondForm_eq_squares (x1 x2 x3 x4 x5 : ℝ) :
    secondForm x1 x2 x3 x4 x5 =
      ((1 : ℝ) / 384) * (32 * x1 - 10 * x2 + 3 * x3 - 21 * x4 + 22 * x5) ^ 2 +
      ((1 : ℝ) / 51840) * (270 * x2 + 215 * x3 - 433 * x4 - 42 * x5) ^ 2 +
      ((1 : ℝ) / 422496) * (326 * x3 - 430 * x4 - 51 * x5) ^ 2 +
      ((1 : ℝ) / 97780440) * (4999 * x4 + 986 * x5) ^ 2 +
      ((10311 : ℝ) / 159968) * (x5) ^ 2 := by
  unfold secondForm
  ring

theorem secondForm_nonneg (x1 x2 x3 x4 x5 : ℝ) : 0 ≤ secondForm x1 x2 x3 x4 x5 := by
  rw [secondForm_eq_squares]
  positivity

/-- The second type also contributes the square of its antisymmetric flag. -/
theorem secondWithSign_nonneg (g0 g1 g2 g3 g4 g5 : ℝ) :
    0 ≤ g0 ^ 2 / 2 + secondForm g1 g2 g3 g4 g5 :=
  add_nonneg (by positivity) (secondForm_nonneg g1 g2 g3 g4 g5)

end W251Quadratic
