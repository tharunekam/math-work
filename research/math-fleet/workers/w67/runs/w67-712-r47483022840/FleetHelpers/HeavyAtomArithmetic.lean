import Mathlib

namespace FleetHelpers.HeavyAtomArithmetic

theorem marks_required {x : ℝ} (hx : 6 / 11 < x) (h : 8 * x ≤ 3 * (2 - x)) :
    False := by linarith

theorem extra_mark_required {x y : ℝ} (hx : 3 / 5 < x) (hy : y ≤ 1)
    (h : 8 * x ≤ 3 * (x + y)) : False := by linarith

theorem outside_owner_required {x : ℝ} (hx : 3 / 5 < x)
    (h : 8 * x ≤ 3 * (1 + x)) : False := by linarith

theorem larger_middle_impossible {y : ℝ} (hy : 3 / 5 < y)
    (h : 8 * y ≤ 3 * (1 + y)) : False := by linarith

theorem heavier_floor {x y : ℝ} (hs : 8 / 5 < x + y)
    (h : 8 * x ≤ 3 * (1 + y)) : 49 / 55 < y := by linarith

theorem spare_mark {x y c : ℝ} (h : 8 * x ≤ 3 * (x + y + c)) :
    5 * x / 3 - y ≤ c := by linarith

theorem private_residual {x y c r : ℝ} (hx : 3 / 5 < x) (h : 8 * x ≤ 3 * (x + y + c))
    (hr : r ≤ 1 - x - c) : r < y - 3 / 5 := by linarith

theorem residual_product {y : ℝ} : (3 / 2) * (y - 3 / 5) * (1 - y) ≤ 3 / 50 := by
  nlinarith [sq_nonneg (y - 4 / 5)]

theorem strong_outgoing {y v s t r : ℝ} (hy : y ≤ 1) (hv : 0 ≤ v)
    (hs : s ≤ y - 3 / 5) (hprice : v ≤ 3 * s / 4)
    (hty : t ≤ 1 - y) (hr : r ^ 2 ≤ 2 * v * t) : r < 1 / 4 := by
  have hvt := mul_le_mul_of_nonneg_left hty hv
  have hp : v ≤ (3 / 4) * (y - 3 / 5) := by linarith
  have hprod := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hy)
  have hsq : r ^ 2 ≤ 3 / 50 := by nlinarith [residual_product (y := y)]
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ r + 1 / 4)]

theorem rectangle_incoming {x rx ry owner incoming : ℝ}
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry)
    (hsum : rx + ry ≤ 2 - 8 * x / 3) (hp : owner ≤ 3 * rx / 4)
    (hi : incoming ≤ owner * ry) :
    incoming ≤ (3 / 16) * (2 - 8 * x / 3) ^ 2 := by
  have hprod := mul_le_mul_of_nonneg_right hp hry
  have ha : 0 ≤ (2 - 8 * x / 3) - (rx + ry) := by linarith
  have hb : 0 ≤ (2 - 8 * x / 3) + (rx + ry) := by linarith
  nlinarith [mul_nonneg ha hb, sq_nonneg (rx - ry)]

theorem weighted_distance {x y d : ℝ} (h : 8 * min x y ≤ 3 * (x + y + d)) :
    8 * min x y / 3 - x - y ≤ d := by linarith

theorem distinct_heavy_words {x y : ℝ} (hx : 3 / 5 < x) (hy : y ≤ 1) :
    0 < 8 * x / 3 - x - y := by linarith

theorem concentration {S D W V T : ℝ} (hW : 0 ≤ W)
    (hbudget : 8 * S + 3 * D ≤ 6 * T)
    (hhessian : 3 * W * T ≤ 6 * S - 8 * V) :
    (8 * S + 3 * D) * W + 16 * V ≤ 12 * S := by
  have hc := mul_le_mul_of_nonneg_right hbudget hW
  nlinarith

theorem concentration_floor {S D W V s : ℝ} (hS : 0 < S) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hV : s * S ≤ V) (h : (8 * S + 3 * D) * W + 16 * V ≤ 12 * S) :
    W ≤ 3 / 2 - 2 * s := by
  by_contra! hbad
  have hp : 0 < S * (W - (3 / 2 - 2 * s)) := mul_pos hS (sub_pos.mpr hbad)
  nlinarith [mul_nonneg hD hW]

theorem summed_concentration {ι : Type*} (s : Finset ι) (group moment : ι → ℝ)
    {mass W S D V : ℝ} (hW : 0 ≤ W) (hm : ∀ i ∈ s, 0 ≤ moment i)
    (hw : ∀ i ∈ s, W ≤ mass - group i)
    (hb : 8 * S + 3 * D ≤ 6 * s.sum moment)
    (hh : 3 * s.sum (fun i => (mass - group i) * moment i) ≤ 6 * S - 8 * V) :
    (8 * S + 3 * D) * W + 16 * V ≤ 12 * S := by
  have hl : W * s.sum moment ≤ s.sum (fun i => (mass - group i) * moment i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (hm i hi)
  exact concentration hW hb (by linarith)

end FleetHelpers.HeavyAtomArithmetic
