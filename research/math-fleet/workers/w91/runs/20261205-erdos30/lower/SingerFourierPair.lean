import SingerCDFTransport

open MeasureTheory Set

namespace W91.SingerFourierPair

/-- The sharp envelope of the paired sine tests appearing after summation
by parts. It covers every common rotation u. -/
theorem paired_sine_le (A B u t : ℝ) :
    |A*Real.sin u-B*Real.sin (u-t)| ≤ Real.sqrt (A^2-2*A*B*Real.cos t+B^2) := by
  let a := A-B*Real.cos t
  let b := B*Real.sin t
  have hn : a^2+b^2=A^2-2*A*B*Real.cos t+B^2 := by
    calc
      a^2+b^2 = A^2-2*A*B*Real.cos t+B^2*(Real.sin t^2+Real.cos t^2) := by
        dsimp [a,b]
        ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  have hs : A*Real.sin u-B*Real.sin (u-t)=a*Real.sin u+b*Real.cos u := by
    dsimp [a,b]
    rw [Real.sin_sub]
    ring
  have hsq : (a*Real.sin u+b*Real.cos u)^2 ≤ a^2+b^2 := by
    calc
      (a*Real.sin u+b*Real.cos u)^2 ≤
          (a^2+b^2)*(Real.sin u^2+Real.cos u^2) := by
        nlinarith only [sq_nonneg (a*Real.cos u-b*Real.sin u)]
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hs]
  rw [hn] at hsq
  exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hsq)

/-- Integration by parts against a signed cumulative density for any
continuously differentiable test with uniformly bounded derivative. -/
theorem test_error_le (D g : ℝ → ℝ) (hD : Continuous D) {l r K : ℝ} (hlr : l ≤ r)
    (hAC : AbsolutelyContinuousOnInterval D l r) (hl : D l=0) (hr : D r=0)
    (hg : ContDiff ℝ 1 g) (hd : ∀ x, |deriv g x| ≤ K) :
    |∫ x in l..r, g x * deriv D x| ≤ K*(∫ x in l..r, |D x|) := by
  have hh := hg.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hAC
  rw [hh, hl, hr, mul_zero, mul_zero, sub_zero, zero_sub, abs_neg]
  have h : ‖∫ x in l..r, deriv g x * D x‖ ≤ ∫ x in l..r, K*|D x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le hlr
    · exact Filter.Eventually.of_forall fun x _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hd x) (abs_nonneg _)
    · exact (hD.abs.intervalIntegrable l r).const_mul K
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using h

/-- Adjacent rotated Fourier terms share the sharp coefficient bound
sqrt(A²-2AB cos(t)+B²) instead of the sum of their separate bounds. -/
theorem paired_cosine_error (D : ℝ → ℝ) (hD : Continuous D) {l r : ℝ} (hlr : l ≤ r)
    (hAC : AbsolutelyContinuousOnInterval D l r) (hl : D l=0) (hr : D r=0)
    (A B t θ : ℝ) :
    |∫ x in l..r, (A*Real.cos (t*x+θ)-B*Real.cos (t*x+θ-t))*deriv D x| ≤
      (|t| * Real.sqrt (A^2-2*A*B*Real.cos t+B^2))*(∫ x in l..r, |D x|) := by
  let g (x : ℝ) := A*Real.cos (t*x+θ)-B*Real.cos (t*x+θ-t)
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  apply test_error_le D g hD hlr hAC hl hr hg
  intro x
  have harg : HasDerivAt (fun z : ℝ => t*z+θ) t x := by
    simpa using (((hasDerivAt_id x).const_mul t).add_const θ)
  have hd := ((harg.cos.const_mul A).sub ((harg.sub_const t).cos.const_mul B)).deriv
  change |deriv (fun z : ℝ => A*Real.cos (t*z+θ)-B*Real.cos (t*z+θ-t)) x| ≤ _
  rw [hd]
  calc
    _ = |t| * |A*Real.sin (t*x+θ)-B*Real.sin (t*x+θ-t)| := by
      rw [← abs_mul, ← abs_neg (t*(A*Real.sin (t*x+θ)-B*Real.sin (t*x+θ-t)))]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paired_sine_le A B (t*x+θ) t) (abs_nonneg _)

end W91.SingerFourierPair
