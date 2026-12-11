import Mathlib

namespace FleetHelpers.OccupancyCommonCore

def mix (c x : ℝ) : ℝ := 1 - c + c * x

theorem mix_mul_gap (c x y : ℝ) :
    mix c (x * y) - mix c x * mix c y =
      c * (1-c) * (1-x) * (1-y) := by
  unfold mix
  ring

theorem mix_nonneg (c x : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    0 ≤ mix c x := by
  unfold mix
  exact add_nonneg (sub_nonneg.mpr hc1) (mul_nonneg hc hx)

theorem mix_mul_ge (c x y : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    mix c x * mix c y ≤ mix c (x * y) := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hc1))
    (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hy1)
  have he := mix_mul_gap c x y
  linarith

theorem prod_bounds (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ xs.prod ∧ xs.prod ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := by
      intro y hy
      exact h y (by simp [hy])
    have hh := ih ht
    simp only [List.prod_cons]
    constructor
    · exact mul_nonneg hx.1 hh.1
    · calc
        x * xs.prod ≤ 1 * xs.prod := mul_le_mul_of_nonneg_right hx.2 hh.1
        _ ≤ 1 := by simpa using hh.2

theorem mix_prod_ge (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    (xs.map (mix c)).prod ≤ mix c xs.prod := by
  induction xs with
  | nil => simp [mix]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := by
      intro y hy
      exact h y (by simp [hy])
    simp only [List.map_cons, List.prod_cons]
    calc
      mix c x * (xs.map (mix c)).prod ≤ mix c x * mix c xs.prod :=
        mul_le_mul_of_nonneg_left (ih ht) (mix_nonneg c x hc hc1 hx.1)
      _ ≤ mix c (x * xs.prod) :=
        mix_mul_ge c x xs.prod hc hc1 hx.2 (prod_bounds xs ht).2

end FleetHelpers.OccupancyCommonCore
