import Mathlib

/-!
Integral cost identities for rank-one adjacency fitting on a twin-class template.
The cost polynomial uses twice the unordered pair count to avoid division.
-/

namespace TwinSingleSplit

/-- The twice-normalized one-class objective with signed external score `s`. -/
def score (s x : ℤ) : ℤ := x * (x - 1) - 2 * s * x

theorem add_delta (s x : ℤ) : score s (x + 1) - score s x = 2 * (x - s) := by
  unfold score
  ring

theorem delete_delta (s x : ℤ) : score s (x - 1) - score s x = 2 * (s - x + 1) := by
  unfold score
  ring

/-- Least cardinality among minimizers supplies the strict deletion inequality. -/
theorem interior_score (s x : ℤ) (ha : score s x ≤ score s (x + 1))
    (hd : score s x < score s (x - 1)) : s = x := by
  have h₁ := add_delta s x
  have h₂ := delete_delta s x
  omega

theorem displacement (x z : ℤ) : score x (x + z) - score x x = z * (z - 1) := by
  unfold score
  ring

theorem joined_pair_improves (x y : ℤ) :
    score x (x + 1) - score x x + (score y (y + 1) - score y y) - 2 < 0 := by
  simp only [add_delta]
  omega

theorem nonedge_transfer (x y z : ℤ) :
    score x (x + z) - score x x + (score y (y - z) - score y y) - 2 * z^2 = 0 := by
  unfold score
  ring

theorem lower_rounding_cost (x : ℤ) : score x 0 - score x x = x * (x + 1) := by
  unfold score
  ring

theorem upper_rounding_cost (x y : ℤ) :
    score x (x + y) - score x x = y * (y - 1) := displacement x y

/-- Twice the errors forced by internal nonedges and missed external edges. -/
def forced (x y : ℤ) : ℤ := x * (x - 1) + 2 * x * y

theorem lower_cross_difference (x y : ℤ) :
    (y+1)*y * forced x y - y*(y-1) * forced x (y+1) = 2*x*y*(x+y) := by
  unfold forced
  ring

theorem ratio_low_slack (x y : ℤ) :
    (x+1)*forced x y - (3*x+1)*(y*(y-1)) =
      (x+1-y)*((3*x+1)*y+x*(x-1)) := by
  unfold forced
  ring

theorem ratio_high_slack (x y : ℤ) :
    (x+1)*forced x y - (3*x+1)*(x*(x+1)) = 2*x*(x+1)*(y-x-1) := by
  unfold forced
  ring

theorem sharp_numerator (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (3*x+1)*min (x*(x+1)) (y*(y-1)) ≤ (x+1)*forced x y := by
  have ha : 0 ≤ 3*x+1 := by omega
  have hb : 0 ≤ x-1 := by omega
  have hxp : 0 < x := by omega
  have hyp : 0 < y := by omega
  by_cases h : y ≤ x+1
  · have hc : 0 ≤ x+1-y := by omega
    have hp : 0 ≤ (x+1-y)*((3*x+1)*y+x*(x-1)) := by positivity
    have hmin := mul_le_mul_of_nonneg_left (min_le_right (x*(x+1)) (y*(y-1))) ha
    linarith only [ratio_low_slack x y, hp, hmin]
  · have hc : 0 ≤ y-x-1 := by omega
    have hp : 0 ≤ 2*x*(x+1)*(y-x-1) := by positivity
    have hmin := mul_le_mul_of_nonneg_left (min_le_left (x*(x+1)) (y*(y-1))) ha
    linarith only [ratio_high_slack x y, hp, hmin]

theorem sharp_ratio (x y d r : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : forced x y ≤ 2*d) (hr : 2*(r-d) ≤ min (x*(x+1)) (y*(y-1))) :
    (3*x+1)*r ≤ (4*x+2)*d := by
  have ha : 0 ≤ 3*x+1 := by omega
  have hb : 0 ≤ x+1 := by omega
  have h₁ := mul_le_mul_of_nonneg_left hr ha
  have h₂ := mul_le_mul_of_nonneg_left hd hb
  linarith only [h₁, h₂, sharp_numerator x y hx hy]

theorem equality_parameter (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : (3*x+1)*min (x*(x+1)) (y*(y-1)) = (x+1)*forced x y) : y = x+1 := by
  have ha : 0 ≤ 3*x+1 := by omega
  have hb : 0 ≤ x-1 := by omega
  have hxp : 0 < x := by omega
  have hyp : 0 < y := by omega
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hc : 0 < x+1-y := by omega
    have hp : 0 < (x+1-y)*((3*x+1)*y+x*(x-1)) := by positivity
    have hmin := mul_le_mul_of_nonneg_left (min_le_right (x*(x+1)) (y*(y-1))) ha
    linarith only [ratio_low_slack x y, hp, hmin, he]
  · have hc : 0 < y-x-1 := by omega
    have hp : 0 < 2*x*(x+1)*(y-x-1) := by positivity
    have hmin := mul_le_mul_of_nonneg_left (min_le_left (x*(x+1)) (y*(y-1))) ha
    linarith only [ratio_high_slack x y, hp, hmin, he]

theorem second_ratio (x d r : ℤ) (hx : 2 ≤ x) (hd : 0 ≤ d)
    (h : (3*x+1)*r ≤ (4*x+2)*d) : 7*r ≤ 10*d := by
  have h₁ : 0 ≤ (2*x-4)*d := mul_nonneg (by omega) hd
  by_contra! hn
  have hp := mul_pos (show 0 < 3*x+1 by omega) (show 0 < 7*r-10*d by omega)
  linarith only [hp, h₁, h]

theorem unit_split_second_ratio (d r : ℤ) (hd : 3 ≤ d) (hr : r ≤ d+1) :
    3*r ≤ 4*d := by omega

end TwinSingleSplit
