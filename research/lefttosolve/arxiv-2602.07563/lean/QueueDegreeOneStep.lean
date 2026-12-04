import QueuePivotRatio

noncomputable section
namespace WastlundQueueDegreeOne

/-- One first-degree row, with real holding size and real disk mark. -/
def hold (t a : ℝ) (u : ℂ) : ℂ := (t:ℂ)*(1-(a:ℂ)*u)

theorem lower_hold (t a : ℝ) (u : ℂ) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hu : ‖u‖ ≤ 1) : 1+t*(1-a) ≤ ‖1+hold t a u‖ := by
  have h := mul_le_mul_of_nonneg_left ((Complex.re_le_norm u).trans hu) ha
  have he : (1+hold t a u).re = 1+t*(1-a*u.re) := by
    simp [hold,Complex.mul_re]
  apply le_trans _ (Complex.re_le_norm _)
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left h ht]

theorem hold_ne (t a : ℝ) (u : ℂ) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hu : ‖u‖ ≤ 1) : 1+hold t a u ≠ 0 := by
  have h := lower_hold t a u ht ha hu
  apply norm_pos_iff.mp
  linarith only [h,mul_nonneg ht (sub_nonneg.mpr ha1)]

/-- Sharp comparison to the real mark -1, including vanishing first holding. -/
theorem transfer_sharp (s t a d : ℝ) (u : ℂ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (ha1 : a ≤ 1) (hd1 : d ≤ 1)
    (hsorted : t*d ≤ (1+t)*a) (hu : ‖u‖ ≤ 1) :
    ‖hold s a u/(1+hold t d u)‖ ≤ s*(1+a)/(1+t*(1+d)) := by
  let b := t*d/(1+t)
  have hc : 0 < 1+t := by linarith
  have hb : 0 ≤ b := div_nonneg (mul_nonneg ht hd) hc.le
  have hba : b ≤ a := (div_le_iff₀ hc).mpr (by linarith only [hsorted])
  have hp := WastlundQueuePivotRatio.paired a b u hb hba ha1 hu
  have hbc : (1+t)*b=t*d := by dsimp [b]; field_simp
  have hc1 : 1+t*(1+d)=(1+t)*(1+b) := by linarith only [hbc]
  have hn : 1+hold t d u = ((1+t:ℝ):ℂ)*(1-(b:ℂ)*u) := by
    have e : (((1+t)*b:ℝ):ℂ)=((t*d:ℝ):ℂ) := congrArg Complex.ofReal hbc
    push_cast at e ⊢
    unfold hold
    linear_combination u*e
  have hn0 := norm_pos_iff.mpr (hold_ne t d u ht hd hd1 hu)
  rw [norm_div,div_le_div_iff₀ hn0 (by positivity : 0<1+t*(1+d))]
  rw [hn,norm_mul,show ‖((1+t:ℝ):ℂ)‖=1+t by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]]
  rw [show ‖hold s a u‖=s*‖1-(a:ℂ)*u‖ by simp [hold,norm_mul,abs_of_nonneg hs],hc1]
  nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hs hc.le)]

theorem transfer_bound (s t a d j : ℝ) (u : ℂ) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : 0 ≤ a) (had : a ≤ d) (hd : d ≤ 1) (hj : 0 < j)
    (hsorted : t*d ≤ (1+t)*a) (hsz : 1+t*(1+d) ≤ 3*j) (hu : ‖u‖ ≤ 1) :
    ‖hold s a u/(1+hold t d u)‖ ≤ 1-1/(3*j) := by
  have ht := hs.trans hst
  have h := transfer_sharp s t a d u hs ht ha (ha.trans had) (had.trans hd) hd hsorted hu
  have hprod : s*(1+a) ≤ t*(1+d) := mul_le_mul hst (by linarith) (by linarith) ht
  have hc : 0 < 1+t*(1+d) := by nlinarith only [mul_nonneg ht (show 0 ≤ 1+d by linarith)]
  have hrec : 1/(3*j) ≤ 1/(1+t*(1+d)) := one_div_le_one_div_of_le hc hsz
  calc
    _ ≤ s*(1+a)/(1+t*(1+d)) := h
    _ ≤ (t*(1+d))/(1+t*(1+d)) := div_le_div_of_nonneg_right hprod hc.le
    _ = 1-1/(1+t*(1+d)) := by field_simp; ring
    _ ≤ _ := by linarith

/-- Consecutive literal first-degree rows imply the divided-increment recurrence. -/
theorem increment {r₂ r₁ r₀ G₂ G₁ h₂ h₁ : ℂ}
    (e₂ : (1+G₂)*r₂=G₂*r₁+h₂) (e₁ : (1+G₁)*r₁=G₁*r₀+h₁)
    (hne : 1+G₂ ≠ 0) :
    r₂-r₁=(G₁/(1+G₂))*(r₁-r₀)+(h₂-h₁)/(1+G₂) := by
  field_simp [hne]
  linear_combination e₂-e₁

end WastlundQueueDegreeOne
