import Mathlib

noncomputable section
namespace WastlundQueuePivotRatio

private theorem affine_sq (a : ℝ) (u : ℂ) :
    ‖1-(a:ℂ)*u‖^2 = 1-2*a*u.re+a^2*‖u‖^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im]
  <;> ring

/-- Exact sharp disk maximum of a paired holding ratio, stated without division. -/
theorem paired (a b : ℝ) (u : ℂ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hu : ‖u‖ ≤ 1) :
    (1+b)*‖1-(a:ℂ)*u‖ ≤ (1+a)*‖1-(b:ℂ)*u‖ := by
  have hpa : 0 ≤ a := hb.trans hba
  have hprod : a*b ≤ 1 := by
    exact (mul_le_of_le_one_left hb ha).trans (hba.trans ha)
  have hre : 0 ≤ 1+u.re := by
    have h := (neg_le_of_abs_le (Complex.abs_re_le_norm u)).trans' (neg_le_neg hu)
    linarith
  have hsq : 0 ≤ 1-‖u‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg u) (show 0 ≤ (1:ℝ) by norm_num)).mpr hu
    nlinarith
  have hid : ((1+a)*‖1-(b:ℂ)*u‖)^2-((1+b)*‖1-(a:ℂ)*u‖)^2 =
      (a-b)*(2*(1-a*b)*(1+u.re)+(a+b+2*a*b)*(1-‖u‖^2)) := by
    rw [mul_pow,mul_pow,affine_sq,affine_sq]
    ring
  have hn : 0 ≤ (a-b)*(2*(1-a*b)*(1+u.re)+(a+b+2*a*b)*(1-‖u‖^2)) := by
    apply mul_nonneg (sub_nonneg.mpr hba) (add_nonneg _ _)
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hprod)) hre
    · exact mul_nonneg (by positivity) hsq
  exact le_of_sq_le_sq (by linarith only [hid,hn]) (mul_nonneg (by linarith) (norm_nonneg _))

/-- A lower bound for the complex normalizing factor of the binomial recursion. -/
theorem damping (a b y h : ℝ) (u : ℂ) (hu : ‖u‖ ≤ 1) (hb : 0 ≤ b)
    (hba : b ≤ a) (ha : a ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hβ : a*(1-y) ≤ b) (hh : 0 ≤ 1-h) :
    ((1-h)*(1-y/2))*‖1-(a:ℂ)*u‖ ≤ ‖((1-h:ℝ):ℂ)*(1-(b:ℂ)*u)‖ := by
  have hcross : (1+a)*(1-y/2) ≤ 1+b := by
    nlinarith only [hβ,mul_nonneg hy (sub_nonneg.mpr ha)]
  have h := (mul_le_mul_of_nonneg_right hcross (norm_nonneg (1-(a:ℂ)*u))).trans
    (paired a b u hb hba ha hu)
  have h' : (1-y/2)*‖1-(a:ℂ)*u‖ ≤ ‖1-(b:ℂ)*u‖ := by
    apply le_of_mul_le_mul_left ?_ (by linarith : 0 < 1+a)
    simpa only [mul_assoc] using h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' hh

theorem slack (y c h : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : 0 ≤ c)
    (hh : h ≤ c*y) :
    (1-y)+(1/2-c)*y ≤ (1-h)*(1-y/2) := by
  have e := mul_le_mul_of_nonneg_right (sub_le_sub_left hh 1) (by linarith : 0 ≤ 1-y/2)
  nlinarith only [e,mul_nonneg hc (sq_nonneg y)]

end WastlundQueuePivotRatio
