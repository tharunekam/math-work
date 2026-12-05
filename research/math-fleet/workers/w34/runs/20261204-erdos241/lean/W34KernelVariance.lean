import Mathlib

/-! # Covariance control and rational comparison for the shifted-correlation kernel -/

namespace W34KernelVariance

noncomputable def slope : ℝ := 151/500

noncomputable def logLower : ℝ := 27440167952/33837890625

noncomputable def logError : ℝ := 1/3808593750

noncomputable def variance (a : ℝ) : ℝ := 2/3-a^2+2*slope*(2-5*a/2)+slope^2/12

theorem variance_antitone {a : ℝ} (ha : logLower ≤ a) :
    variance a ≤ variance logLower := by
  have hpos : 0 ≤ logLower := by norm_num [logLower]
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (hpos.trans ha) hpos)
  have h₂ := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ slope by norm_num [slope])
  unfold variance
  nlinarith only [h₁,h₂]

theorem rational_margin :
    0 < 184613/200000-logLower-logError-3*slope/10 ∧
    3*variance logLower < (184613/200000-logLower-logError-3*slope/10)^2 := by
  norm_num [variance,logLower,logError,slope]

theorem correlation_coefficient {a z m E : ℝ} (ha : logLower ≤ a)
    (ha' : a ≤ logLower+logError) (hm : 1/5 ≤ m) (hz : z^2 ≤ 3*variance a)
    (he : E=a+slope/2+z-slope*m) :
    2*E < 184613/100000 ∧ 2*E < 24/13 := by
  have hv := variance_antitone ha
  obtain ⟨hpos,hgap⟩ := rational_margin
  have hz' : z < 184613/200000-logLower-logError-3*slope/10 := by
    by_contra! hh
    have hh' := mul_self_le_mul_self hpos.le hh
    nlinarith only [hh',hz,hv,hgap]
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ slope by norm_num [slope])
  constructor <;> linarith only [ha',hz',he,hmul]

theorem covariance_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H} {V : ℝ} (hf : ‖f‖^2 ≤ 3) (hg : ‖g‖^2 ≤ V) :
    (inner ℝ f g)^2 ≤ 3*V := by
  have h := abs_real_inner_le_norm f g
  have hmul := mul_le_mul hf hg (sq_nonneg ‖g‖) (by norm_num : (0:ℝ) ≤ 3)
  calc
    (inner ℝ f g)^2 = |inner ℝ f g|^2 := (sq_abs _).symm
    _ ≤ (‖f‖ * ‖g‖)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ‖f‖^2 * ‖g‖^2 := mul_pow _ _ _
    _ ≤ 3 * V := hmul

end W34KernelVariance
