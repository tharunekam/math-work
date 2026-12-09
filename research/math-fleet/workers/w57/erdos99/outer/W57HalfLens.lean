import W57NearUnitLens

open Set MeasureTheory
open scoped Interval
namespace W57.NearUnitLens

/-- The two half-intervals have different guaranteed common-chord lengths. -/
theorem lensDrop_ge_101_over_200 {δ : ℝ} (hp : 0 ≤ δ) (hmax : δ ≤ 1/20) :
    (101/200 : ℝ)*δ ≤ lensDrop δ := by
  have hc : Continuous chord := by unfold chord; fun_prop
  have hfirst : (53/100:ℝ) ≤ chord (1+δ/2) := by
    apply Real.le_sqrt_of_sq_le
    have hs := sq_le_sq' (by linarith : -(41/40:ℝ) ≤ 1+δ/2) (by linarith : 1+δ/2 ≤ 41/40)
    linarith only [hs]
  have h₁ := (mul_le_mul_of_nonneg_right hfirst (by linarith : 0 ≤ δ/2)).trans
    (lensDrop_lower (by linarith : 0 ≤ δ/2))
  have h₂ := intervalIntegral.integral_mono_on (μ := volume)
    (show 1+δ/2 ≤ 1+δ by linarith)
    (f := fun _ : ℝ => (12/25:ℝ)) (g := chord)
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (by
      intro x hx
      apply Real.le_sqrt_of_sq_le
      have hs := sq_le_sq' (by linarith [hx.1] : -(21/20:ℝ) ≤ x) (by linarith [hx.2] : x ≤ 21/20)
      linarith only [hs])
  rw [intervalIntegral.integral_const] at h₂
  simp only [smul_eq_mul] at h₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 1 (1+δ/2))
    (hc.intervalIntegrable (μ := volume) (1+δ/2) (1+δ))
  unfold lensDrop at h₁ ⊢
  linarith only [h₁,h₂,hadd]

theorem five_halves_edges {D n e : ℝ} (hD : 160 ≤ D) (hn : 0 < n)
    (hbudget : (3*n-e)*lensDrop (8/D)*D^2 ≤ n*(2*D+2*radius)) :
    (5/2:ℝ)*n < e := by
  have hp : 0 < D := by linarith
  have hsmall : 8/D ≤ 1/20 := (div_le_iff₀ hp).mpr (by linarith)
  have hdisc := mul_le_mul_of_nonneg_right
    (lensDrop_ge_101_over_200 (by positivity : 0 ≤ 8/D) hsmall) hp.le
  have heq : (101/200:ℝ)*(8/D)*D = 101/25 := by field_simp <;> ring
  rw [heq] at hdisc
  have hr : radius ≤ 1 := by
    unfold radius
    have hs : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  by_contra! hfail
  have hdef : n/2 ≤ 3*n-e := by linarith only [hfail]
  have hdef' : 0 ≤ 3*n-e := (show 0 ≤ n/2 by positivity).trans hdef
  have hlo := mul_le_mul_of_nonneg_right (mul_le_mul hdef hdisc (by norm_num) hdef') hp.le
  have hgap : 2*D+2*radius < (101/50)*D := by linarith only [hr,hD]
  have hhi := mul_lt_mul_of_pos_left hgap hn
  nlinarith only [hbudget,hlo,hhi]

#print axioms lensDrop_ge_101_over_200
#print axioms five_halves_edges

end W57.NearUnitLens
