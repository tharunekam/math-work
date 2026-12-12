import Mathlib

namespace W57.ThinAnnuli

/-- Crossing both rays at positive parameters excludes their short cone. -/
theorem positive_ray_crossing (ux uy vx vy a b : ℝ)
    (huv : 0 < ux * vy - uy * vx) (ha : 0 < a) (hb : 0 < b) :
    0 < ux * (b * vy - a * uy) - uy * (b * vx - a * ux) ∧
      (b * vx - a * ux) * vy - (b * vy - a * uy) * vx < 0 := by
  constructor
  · calc
      0 < b * (ux * vy - uy * vx) := mul_pos hb huv
      _ = ux * (b * vy - a * uy) - uy * (b * vx - a * ux) := by ring
  · calc
      (b * vx - a * ux) * vy - (b * vy - a * uy) * vx =
          -(a * (ux * vy - uy * vx)) := by ring
      _ < 0 := neg_neg_of_pos (mul_pos ha huv)

/-- The scalar midpoint estimate for two original diameter chords. -/
theorem diameter_midpoint_budget (mx my wx wy zx zy D : ℝ)
    (hw : wx ^ 2 + wy ^ 2 = D ^ 2)
    (hz : zx ^ 2 + zy ^ 2 = D ^ 2)
    (hp : (mx + (wx + zx) / 2) ^ 2 + (my + (wy + zy) / 2) ^ 2 ≤ D ^ 2)
    (hm : (mx - (wx + zx) / 2) ^ 2 + (my - (wy + zy) / 2) ^ 2 ≤ D ^ 2) :
    mx ^ 2 + my ^ 2 ≤ ((wx - zx) ^ 2 + (wy - zy) ^ 2) / 4 := by
  nlinarith only [hw, hz, hp, hm]

/-- Algebraic identity behind inversion of the circle difference map. -/
theorem circle_difference_projection (wx wy dx dy D : ℝ)
    (hw : wx ^ 2 + wy ^ 2 = D ^ 2)
    (hz : (wx + dx) ^ 2 + (wy + dy) ^ 2 = D ^ 2) :
    2 * (wx * dx + wy * dy) = -(dx ^ 2 + dy ^ 2) ∧
      (wx + dx / 2) ^ 2 + (wy + dy / 2) ^ 2 =
        D ^ 2 - (dx ^ 2 + dy ^ 2) / 4 := by
  constructor <;> nlinarith only [hw, hz]

/-- In the ultrathin regime the two candidate-start balls have radius < 1/2. -/
theorem robust_inverse_radius (D e : ℝ)
    (hD : 160 ≤ D) (he : 0 ≤ e) (hbudget : 100 * D * e ≤ 1) :
    (4 * D + 1) * (4 * e) < 1 / 2 := by
  have hprod := mul_nonneg (show 0 ≤ D - 160 by linarith) he
  have hsmall : 16000 * e ≤ 1 := by nlinarith only [hprod, hbudget]
  nlinarith only [hsmall, hbudget]

/-- The two terms in the lifted determinant estimate are uniformly small. -/
theorem thin_determinant_budget (D L e : ℝ)
    (hD : 160 ≤ D) (hL : 1 ≤ L) (hLD : L ≤ D) (he : 0 ≤ e)
    (heD : 100 * D * e ≤ 1) (heL : 1000 * e * L ^ 3 ≤ 1) :
    24 * e * L ^ 3 + 96 * D * e ^ 2 * L ≤ 21 / 625 := by
  have hd : 0 ≤ D := by linarith
  have hde0 : 0 ≤ D * e := mul_nonneg hd he
  have hde : D * e ≤ 1 / 100 := by nlinarith only [heD]
  have hsq : (D * e) * (D * e) ≤ (1 / 100 : ℝ) * (1 / 100) :=
    mul_le_mul hde hde hde0 (by norm_num)
  have hterm := mul_le_mul_of_nonneg_left hLD
    (show 0 ≤ D * e ^ 2 by positivity)
  nlinarith only [hsq, hterm, heL]

/-- The two Cramer identities for a circle through three Eisenstein sites. -/
theorem eisenstein_center_cramer (a b c d x y : ℝ)
    (h1 : (2 * a + b) * x + (a + 2 * b) * y = a ^ 2 + a * b + b ^ 2)
    (h2 : (2 * c + d) * x + (c + 2 * d) * y = c ^ 2 + c * d + d ^ 2) :
    3 * (a * d - b * c) * x =
        (c + 2 * d) * (a ^ 2 + a * b + b ^ 2) -
          (a + 2 * b) * (c ^ 2 + c * d + d ^ 2) ∧
      3 * (a * d - b * c) * y =
        (2 * a + b) * (c ^ 2 + c * d + d ^ 2) -
          (2 * c + d) * (a ^ 2 + a * b + b ^ 2) := by
  constructor
  · calc
      3 * (a * d - b * c) * x =
          (c + 2 * d) * ((2 * a + b) * x + (a + 2 * b) * y) -
            (a + 2 * b) * ((2 * c + d) * x + (c + 2 * d) * y) := by ring
      _ = _ := by rw [h1, h2]
  · calc
      3 * (a * d - b * c) * y =
          (2 * a + b) * ((2 * c + d) * x + (c + 2 * d) * y) -
            (2 * c + d) * ((2 * a + b) * x + (a + 2 * b) * y) := by ring
      _ = _ := by rw [h1, h2]

/-- Once the geometric chord budgets are supplied, exceptional terminals
must absorb the remaining original diameter multiplicity. -/
theorem exceptional_terminal_budget (D b m gg gb bb E F : ℝ)
    (hD : D ≤ gg + gb + bb)
    (hgg : gg ≤ F) (hgb : gb ≤ m * b + E) (hbb : bb ≤ b) :
    D ≤ (m + 1) * b + E + F := by
  nlinarith only [hD, hgg, hgb, hbb]

end W57.ThinAnnuli
