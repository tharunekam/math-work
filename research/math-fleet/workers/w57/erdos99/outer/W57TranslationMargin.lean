import Mathlib

open Set Metric
open scoped Classical

namespace W57.TranslationMargin

/-- A unit ball about an inaccessible center cannot have a boundary point
strictly inside every diameter constraint. -/
private theorem exists_large_at_unit_boundary {C : Finset ℂ} {D : ℝ}
    (hgap : ∀ t : ℂ, (∀ d ∈ C, dist t d ≤ D) → ∀ c ∈ C, 1 ≤ dist t c)
    {c x : ℂ} (hc : c ∈ C) (hx : dist x c = 1) :
    ∃ d ∈ C, D ≤ dist x d := by
  classical
  by_contra! h
  let V : Set ℂ := ⋂ d : ↥C, ball (d:ℂ) D
  have ho : IsOpen V := isOpen_iInter_of_finite fun _ => isOpen_ball
  have hv : x ∈ V := mem_iInter.mpr (fun d => mem_ball.mpr (h _ d.property))
  have hcl : x ∈ closure (ball c 1) := by
    rw [closure_ball c one_ne_zero]
    exact mem_closedBall.mpr hx.le
  obtain ⟨t,htV,htc⟩ := mem_closure_iff.mp hcl V ho hv
  have hu : ∀ d ∈ C, dist t d ≤ D := fun d hd =>
    (mem_ball.mp (mem_iInter.mp htV ⟨d,hd⟩)).le
  exact (not_lt_of_ge (hgap t hu c hc)) (mem_ball.mp htc)

/-- Positive margin, retaining the slack in the upper bound on the witness d. -/
theorem exists_weighted_margin {C : Finset ℂ} {D : ℝ}
    (hstart : ∀ c ∈ C, 1 < ‖c‖ ∧ ‖c‖ ≤ D)
    (hgap : ∀ t : ℂ, (∀ d ∈ C, dist t d ≤ D) → ∀ c ∈ C, 1 ≤ dist t c)
    {c : ℂ} (hc : c ∈ C) :
    ∃ d ∈ C, D^2-‖d‖^2 ≤ (‖c‖-1)*(dist c d^2-D^2-‖c‖) := by
  classical
  have ha := (hstart c hc).1
  have hpos : 0 < ‖c‖ := lt_trans zero_lt_one ha
  have hcoef : 0 ≤ 1-‖c‖⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ ha).le
  let x := (1-‖c‖⁻¹) • c
  have hx : dist x c = 1 := by
    have he : x-c = (-‖c‖⁻¹) • c := by
      change (1-‖c‖⁻¹) • c - c = (-‖c‖⁻¹) • c
      rw [sub_smul,one_smul,neg_smul]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨d,hd,hxd⟩ := exists_large_at_unit_boundary hgap hc hx
  have identity : ‖c‖*dist x d^2 = ‖d‖^2 + (‖c‖-1)*dist c d^2 - ‖c‖*(‖c‖-1) := by
    dsimp only [x]
    simp only [dist_eq_norm,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hcoef,real_inner_smul_left]
    field_simp [hpos.ne'] <;> ring
  have hD : 0 ≤ D := (norm_nonneg c).trans (hstart c hc).2
  have hs := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hD dist_nonneg).mpr hxd) hpos.le
  exact ⟨d,hd,by linarith only [hs,identity]⟩

/-- Every cross center c has another center with squared separation exceeding
D squared by at least the original length of c. -/
theorem exists_margin {C : Finset ℂ} {D : ℝ} (hstart : ∀ c ∈ C, 1 < ‖c‖ ∧ ‖c‖ ≤ D)
    (hgap : ∀ t : ℂ, (∀ d ∈ C, dist t d ≤ D) → ∀ c ∈ C, 1 ≤ dist t c)
    {c : ℂ} (hc : c ∈ C) :
    ∃ d ∈ C, D^2+‖c‖ ≤ dist c d^2 := by
  obtain ⟨d,hd,hw⟩ := exists_weighted_margin hstart hgap hc
  have hlo : 0 ≤ D^2-‖d‖^2 := sub_nonneg.mpr
    ((sq_le_sq₀ (norm_nonneg d) ((norm_nonneg d).trans (hstart d hd).2)).mpr (hstart d hd).2)
  have hpos := sub_pos.mpr (hstart c hc).1
  have h := nonneg_of_mul_nonneg_right (hlo.trans hw) hpos
  exact ⟨d,hd,by linarith only [h]⟩

#print axioms exists_weighted_margin
#print axioms exists_margin

end W57.TranslationMargin
