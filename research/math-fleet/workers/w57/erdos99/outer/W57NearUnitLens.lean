import Mathlib

/-! Circle-lens area discounts and edge counts for the approximate Erdős 99 triangle. -/

open MeasureTheory Set
open scoped Interval BigOperators

namespace W57.NearUnitLens

noncomputable def radius : ℝ := Real.sqrt 3 / 3

noncomputable def chord (s : ℝ) : ℝ := Real.sqrt (4 / 3 - s^2)

/-- Overlap of the two radius-`1/√3` disks when their centers are one apart. -/
noncomputable def unitLens : ℝ := Real.pi / 9 - Real.sqrt 3 / 6

/-- Area lost as the distance between the centers increases from one to `1+δ`. -/
noncomputable def lensDrop (δ : ℝ) : ℝ := ∫ s in (1 : ℝ)..1+δ, chord s

/-- Lens area by integration of the common chord, for center distance between zero and
twice the radius. The formula also evaluates to zero beyond twice the radius. -/
noncomputable def lens (s : ℝ) : ℝ := ∫ x in s..2*radius, chord x

private theorem chord_continuous : Continuous chord := by
  unfold chord
  fun_prop

theorem lens_difference (δ : ℝ) : lens 1 - lens (1+δ) = lensDrop δ := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (chord_continuous.intervalIntegrable (μ := volume) 1 (1+δ))
    (chord_continuous.intervalIntegrable (μ := volume) (1+δ) (2*radius))
  dsimp [lens, lensDrop]
  linarith only [h]

theorem baseline : Real.pi / 3 - 3*unitLens = Real.sqrt 3 / 2 := by
  unfold unitLens
  ring

theorem lensDrop_lower {δ : ℝ} (hδ : 0 ≤ δ) :
    chord (1+δ)*δ ≤ lensDrop δ := by
  have hm := intervalIntegral.integral_mono_on (μ := volume)
    (show (1:ℝ) ≤ 1+δ by linarith)
    (f := fun _ : ℝ => chord (1+δ)) (g := chord)
    (continuous_const.intervalIntegrable _ _) (chord_continuous.intervalIntegrable _ _)
    (by
      intro x hx
      apply Real.sqrt_le_sqrt
      have hs := sq_le_sq' (by linarith [hx.1] : -(1+δ) ≤ x) hx.2
      linarith only [hs])
  rw [intervalIntegral.integral_const] at hm
  simpa [lensDrop, smul_eq_mul, mul_comm] using hm

theorem lensDrop_ge_twelve_over_25 {δ : ℝ} (hδ : 0 ≤ δ) (hmax : δ ≤ 1/20) :
    (12/25 : ℝ)*δ ≤ lensDrop δ := by
  have hs := sq_le_sq' (by linarith : -(21/20 : ℝ) ≤ 1+δ)
    (by linarith : 1+δ ≤ 21/20)
  have hc : (12/25 : ℝ) ≤ chord (1+δ) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hs]
  exact (mul_le_mul_of_nonneg_right hc hδ).trans (lensDrop_lower hδ)

private theorem sqrt_three_mul_radius : Real.sqrt 3 * radius = 1 := by
  unfold radius
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem radius_le_one : radius ≤ 1 := by
  unfold radius
  have h : Real.sqrt 3 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith

/-- Cancellation of the area of the optimal bulk packing against the isodiametric bound. -/
theorem normalized_budget {n e D δ : ℝ} (hD : 0 ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*n)
    (harea : n*Real.sqrt 3/2 + (3*n-e)*lensDrop δ ≤ Real.pi*(D+2*radius)^2/4) :
    (3*n-e)*lensDrop δ*D^2 ≤ n*(2*D+2*radius) := by
  have hr : 0 ≤ radius := by unfold radius; positivity
  have hbase : Real.pi*D^2/4 ≤ n*Real.sqrt 3/2 := by linarith only [hdensity]
  have heq : Real.pi*(D+2*radius)^2/4 =
      Real.pi*D^2/4 + Real.pi*(radius*D+radius^2) := by ring
  rw [heq] at harea
  have hb : (3*n-e)*lensDrop δ ≤ Real.pi*(radius*D+radius^2) := by
    linarith only [hbase,harea]
  calc
    _ ≤ (Real.pi*(radius*D+radius^2))*D^2 :=
      mul_le_mul_of_nonneg_right hb (sq_nonneg D)
    _ = (Real.pi*D^2)*(radius*D+radius^2) := by ac_rfl
    _ ≤ (2*Real.sqrt 3*n)*(radius*D+radius^2) :=
      mul_le_mul_of_nonneg_right hdensity (by positivity)
    _ = n*(2*(Real.sqrt 3*radius)*D+2*(Real.sqrt 3*radius)*radius) := by ring
    _ = _ := by rw [sqrt_three_mul_radius]; ring

/-- If the inverse-diameter tolerance exceeds the boundary budget in common-chord
area, the graph has more edges than any triangle-free planar graph on its vertices. -/
theorem more_than_two_edges_of_discount {n e D δ : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ)
    (hbudget : (3*n-e)*lensDrop δ*D^2 ≤ n*(2*D+2*radius))
    (hgap : 2*D+2*radius < lensDrop δ*D^2) : 2*n < e := by
  have hdrop : 0 ≤ lensDrop δ :=
    (mul_nonneg (Real.sqrt_nonneg _) hδ).trans (lensDrop_lower hδ)
  by_contra! he
  have hlo := mul_le_mul_of_nonneg_right (show n ≤ 3*n-e by linarith)
    (mul_nonneg hdrop (sq_nonneg D))
  have hhi := mul_lt_mul_of_pos_left hgap hn
  nlinarith only [hlo,hhi,hbudget]

theorem short_edges_of_normalized_budget {n e D : ℝ} (hD : 160 ≤ D) (hn : 0 < n)
    (hbudget : (3*n-e)*lensDrop (8/D)*D^2 ≤ n*(2*D+2*radius)) :
    (47/19 : ℝ)*n < e := by
  have hpos : 0 < D := by linarith
  have hδ : 0 ≤ 8/D := by positivity
  have hmax : 8/D ≤ 1/20 := (div_le_iff₀ hpos).2 (by linarith)
  have hc := mul_le_mul_of_nonneg_right (lensDrop_ge_twelve_over_25 hδ hmax) hpos.le
  have hcancel : (12/25 : ℝ)*(8/D)*D = 96/25 := by field_simp; ring
  rw [hcancel] at hc
  by_contra! he
  have hdef : (10/19 : ℝ)*n ≤ 3*n-e := by linarith
  have hnon : 0 ≤ 3*n-e := (by positivity : (0:ℝ) ≤ (10/19 : ℝ)*n).trans hdef
  have hlo := mul_le_mul_of_nonneg_right (mul_le_mul hdef hc (by norm_num) hnon) hpos.le
  have hnum : 2*D+2*radius < (10/19 : ℝ)*(96/25)*D := by
    linarith only [hD,radius_le_one]
  have hhi := mul_lt_mul_of_pos_left hnum hn
  nlinarith only [hhi,hlo,hbudget]

theorem short_edges_gt_47_over_19 {n e D : ℝ} (hD : 160 ≤ D) (hn : 0 < n)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*n)
    (harea : n*Real.sqrt 3/2 + (3*n-e)*lensDrop (8/D) ≤ Real.pi*(D+2*radius)^2/4) :
    (47/19 : ℝ)*n < e :=
  short_edges_of_normalized_budget hD hn (normalized_budget (by linarith) hdensity harea)

#print axioms lens_difference
#print axioms lensDrop_ge_twelve_over_25
#print axioms short_edges_gt_47_over_19

end W57.NearUnitLens
