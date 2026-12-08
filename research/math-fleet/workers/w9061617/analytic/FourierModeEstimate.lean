import SharpPoissonWindow
import PairedModeTail

namespace Fleet687.ClassicalPairs
open Set MeasureTheory

/-- An interval beginning and ending at integers has opposite far modes whose
leading boundary terms cancel even when the endpoint phases differ. -/
theorem far_window_mode {a b : ℕ} (ab : a ≤ b) (F : ℝ → ℂ) (p dp : ℝ → ℝ)
    {M : ℝ} (pbound : ∀ x ∈ uIcc (a:ℝ) b, |p x| ≤ M)
    (df : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt F (Complex.I*(p x:ℂ)*F x) x)
    (hp : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt p (dp x) x)
    (cdp : ContinuousOn dp (uIcc (a:ℝ) b)) (normF : ∀ x ∈ uIcc (a:ℝ) b, ‖F x‖=1)
    (sign : (∀ x ∈ uIcc (a:ℝ) b, 0 ≤ dp x) ∨ (∀ x ∈ uIcc (a:ℝ) b, dp x ≤ 0))
    {k : ℤ} (kpos : 0<|(k:ℝ)|) (large : M ≤ |(k:ℝ)|) :
    ‖(windowMode a b F k+windowMode a b F (-k))/2‖ ≤ 8*M/(k:ℝ)^2 := by
  let s := fun l:ℤ ↦ -2*Real.pi*(l:ℝ)
  let c := fun l:ℤ ↦ (Complex.I*(s l:ℂ))⁻¹
  have sabs (l:ℤ) : |s l|=2*Real.pi*|(l:ℝ)| := by
    simp [s,abs_mul,abs_of_pos Real.pi_pos]
  have wi (l:ℤ) (n:ℕ) : windowChar l n=1 := by
    calc
      _ = windowChar l 0 := by simpa only [zero_add] using windowChar_shift l n 0
      _ = 1 := AddCircle.fourier_eval_zero _
  have one (l:ℤ) (pos : 0<|(l:ℝ)|) (far : M ≤ |(l:ℝ)|) :
      ‖windowMode a b F l-c l*(F b-F a)‖ ≤ 8*M/(s l)^2 := by
    have ds : 0<|s l| := by rw [sabs]; positivity
    have sep : 2*M ≤ |s l| := by
      rw [sabs]
      nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi-1) pos.le]
    let G := fun x ↦ windowChar l x*F x
    have dG (x : ℝ) (hx : x∈uIcc (a:ℝ) b) :
        HasDerivAt G (Complex.I*((p x+s l:ℝ):ℂ)*G x) x := by
      have dq := AddCircle.hasDerivAt_fourier_neg 1 l x
      convert dq.mul (df x hx) using 1 <;>
        dsimp [G,windowChar,s] <;> push_cast <;> ring
    have nG (x : ℝ) (hx : x∈uIcc (a:ℝ) b) : ‖G x‖=1 := by
      have hc : ‖windowChar l x‖=1 := Circle.norm_coe _
      rw [show G x=windowChar l x*F x from rfl, norm_mul,hc,normF x hx,one_mul]
    have bound := far_mode_with_boundary G p dp (a:=(a:ℝ)) (b:=(b:ℝ))
      (by exact_mod_cast ab) ds sep pbound dG hp cdp nG sign
    simpa only [windowMode,G,wi,one_mul,c] using bound
  have first := one k kpos large
  have second := one (-k) (by simpa using kpos) (by simpa using large)
  have ns : s (-k) = -s k := by simp [s]
  have nc : c (-k) = -c k := by simp [c,ns]
  rw [nc,ns,neg_sq] at second
  have result := paired_mode_bound first second
  refine result.trans (div_le_div_of_nonneg_left ?_ (sq_pos_of_ne_zero (abs_pos.mp kpos)) ?_)
  · have := pbound a left_mem_uIcc
    linarith [abs_nonneg (p a)]
  · have h : |(k:ℝ)| ≤ |s k| := by
      rw [sabs]
      nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ 2*Real.pi-1) kpos.le]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

#print axioms far_window_mode
end Fleet687.ClassicalPairs
