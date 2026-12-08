import DiscreteCurvatureTest
import LogWindowPhase

namespace Fleet687.ClassicalPairs
open Set Finset MeasureTheory Filter Topology

/-- With angular speed at most one, the opposite first modes already belong
to the paired tail. Only the unshifted integral remains. -/
theorem small_slope_zero_mode {a b : ℕ} (ab : a ≤ b) (F : ℝ → ℂ) (hF : Continuous F)
    (p dp : ℝ → ℝ) (pb : ∀ x ∈ uIcc (a:ℝ) b, |p x| ≤ 1)
    (df : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt F (Complex.I*(p x:ℂ)*F x) x)
    (hp : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt p (dp x) x)
    (cd : ContinuousOn dp (uIcc (a:ℝ) b)) (unit : ∀ x ∈ uIcc (a:ℝ) b, ‖F x‖=1)
    (sign : (∀ x ∈ uIcc (a:ℝ) b, 0 ≤ dp x) ∨ (∀ x ∈ uIcc (a:ℝ) b, dp x ≤ 0)) :
    ‖(∑ n ∈ Icc a b, F n) - windowMode a b F 0‖ ≤ 33 := by
  let S := ∑ n ∈ Icc a b, F n
  let J := windowMode a b F
  have cut : ‖S-(J 0+(J 1+J (-1)))‖ ≤ 17 := by
    simpa [S,J] using closed_poisson_error (K:=1) ab (by decide) F hF p dp
      (M:=1) (by norm_num) pb df hp cd unit sign
  have tail := far_window_mode ab F p dp pb df hp cd unit sign (k:=1) (by norm_num) (by norm_num)
  have small : ‖J 1+J (-1)‖ ≤ 16 := by
    change ‖(J 1+J (-1))/2‖ ≤ 8*1/(1:ℝ)^2 at tail
    rw [norm_div] at tail
    norm_num at tail
    linarith
  change ‖S-J 0‖ ≤ 33
  rw [show S-J 0=(S-(J 0+(J 1+J (-1))))+(J 1+J (-1)) by ring]
  exact (norm_add_le _ _).trans (by linarith)

theorem coarse_large_log {c : ℝ} {P m : ℕ} (cp : 0<c) (P1 : 1 ≤ P)
    (pm : P ≤ m) (right : m<2*P) (cP : c ≤ P) (range : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n ∈ Icc P m,windowLog c n‖ ≤ 800*Real.sqrt (P:ℝ) := by
  let U := 2*Real.pi
  let f := fun x:ℝ ↦ U*(c*Real.log (max (1/2) x))
  let p := fun x:ℝ ↦ U*(c/x)
  let dp := fun x:ℝ ↦ U*(-c/x^2)
  have u6 : 6<U := by dsimp [U]; linarith [Real.pi_gt_three]
  have u8 : U ≤ 8 := by dsimp [U]; linarith [Real.pi_lt_four]
  have up : 0<U := by linarith
  have p1 : (1:ℝ) ≤ P := by exact_mod_cast P1
  have pp : (0:ℝ)<P := by linarith
  have pr : (P:ℝ) ≤ m := by exact_mod_cast pm
  have mr : (m:ℝ) ≤ 2*P := by exact_mod_cast right.le
  have sr : 1 ≤ Real.sqrt (P:ℝ) := by simpa using Real.sqrt_le_sqrt p1
  have intv : uIcc (P:ℝ) m=Icc (P:ℝ) m := uIcc_of_le pr
  have xp {x:ℝ} (hx:x∈Icc (P:ℝ) m) : 0<x := pp.trans_le hx.1
  have df (x:ℝ) (hx:x∈Icc (P:ℝ) m) : HasDerivAt f (p x) x := by
    have hh : (1/2:ℝ)<x := by linarith [hx.1]
    have eq : f =ᶠ[nhds x] (fun y ↦ U*(c*Real.log y)) := by
      filter_upwards [Ioi_mem_nhds hh] with y hy
      simp [f,max_eq_right hy.le]
    convert ((((Real.hasDerivAt_log (xp hx).ne').const_mul c).const_mul U).congr_of_eventuallyEq eq) using 1 <;>
      simp [p,div_eq_mul_inv] <;> ring
  have d2 (x:ℝ) (hx:x∈Icc (P:ℝ) m) : HasDerivAt p (dp x) x := by
    simpa only [p,dp,Int.cast_zero,sub_zero] using
      (logWindow_second (c:=c) (xp hx) 0).const_mul U
  have cd : ContinuousOn dp (Icc (P:ℝ) m) :=
    continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx ↦ pow_ne_zero _ (xp hx).ne'))
  have sign (x:ℝ) (hx:x∈Icc (P:ℝ) m) : dp x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos up.le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (sq_nonneg _))
  have absp (x:ℝ) (hx:x∈Icc (P:ℝ) m) : |p x|=(U*c)/x := by
    rw [abs_of_nonneg (mul_nonneg up.le (div_nonneg cp.le (xp hx).le))]
    dsimp only [p]
    ring
  by_cases far : U*c ≤ P
  · have bound (x:ℝ) (hx:x∈Icc (P:ℝ) m) : |p x| ≤ 1 := by
      rw [absp x hx]
      exact (div_le_one (xp hx)).mpr (far.trans hx.1)
    have cut := small_slope_zero_mode pm (windowLog c) (windowLog_continuous c) p dp
      (by simpa only [intv] using bound)
      (fun x hx ↦ windowLog_derivative (by rw [intv] at hx; linarith [hx.1] : 1/2<x))
      (by simpa only [intv] using d2) (by simpa only [intv] using cd)
      (fun x _ ↦ windowLog_norm c x) (Or.inr (by simpa only [intv] using sign))
    have zero := first_derivative_integral (logWindowPhase c 0) (fun x:ℝ ↦ c/x-(0:ℤ))
      (fun x:ℝ ↦ -c/x^2) pr up (show 0<c/(2*P) by positivity)
      (fun x hx ↦ logWindow_derivative (xp (intv ▸ hx)) 0)
      (fun x hx ↦ logWindow_second (xp (intv ▸ hx)) 0)
      (by rw [intv]; exact continuousOn_const.div (continuousOn_id.pow 2) (fun x hx ↦ pow_ne_zero _ (xp hx).ne'))
      (fun x hx ↦ by
        rw [intv] at hx
        simpa only [Int.cast_zero,sub_zero,abs_of_nonneg (div_nonneg cp.le (xp hx).le)] using
          div_le_div_of_nonneg_left cp.le (xp hx) (hx.2.trans mr))
      (Or.inr (fun x _ ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (sq_nonneg _)))
    rw [← mode_integral_log P1 pm c 0] at zero
    let S := ∑ n∈Icc P m,windowLog c n
    let I := windowMode P m (windowLog c) 0
    have sum := (norm_add_le (S-I) I).trans (add_le_add cut zero)
    rw [sub_add_cancel] at sum
    have rt : Real.sqrt (P:ℝ) ≤ 16*c := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    have ratio : (P:ℝ) ≤ 16*c*Real.sqrt (P:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right rt (Real.sqrt_nonneg (P:ℝ)),Real.sq_sqrt pp.le]
    refine sum.trans ?_
    have bound' : 4/(U*(c/(2*P))) ≤ 128*Real.sqrt (P:ℝ) := by
      rw [show 4/(U*(c/(2*P)))=8*(P:ℝ)/(U*c) by field_simp [up.ne',pp.ne',cp.ne'] <;> ring]
      apply (div_le_iff₀ (mul_pos up cp)).mpr
      nlinarith [mul_nonneg (by linarith : 0 ≤ U-1) (mul_nonneg cp.le (Real.sqrt_nonneg (P:ℝ)))]
    linarith
  · have cf : Continuous f := continuous_const.mul (continuous_const.mul
      ((continuous_const.max continuous_id).log (fun x ↦
        (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ x)).ne')))
    let lam := 1/(4*(P:ℝ))
    have lp : 0<lam := by dsimp [lam]; positivity
    have bound (x:ℝ) (hx:x∈Icc (P:ℝ) m) : |p x| ≤ 8 := by
      rw [absp x hx,div_le_iff₀ (xp hx)]
      nlinarith [mul_le_mul_of_nonneg_left (cP.trans hx.1) up.le,
        mul_le_mul_of_nonneg_right u8 (xp hx).le]
    have lower (x:ℝ) (hx:x∈Icc (P:ℝ) m) : lam ≤ |dp x| := by
      have xx := pow_le_pow_left₀ (xp hx).le (hx.2.trans mr) 2
      rw [show |dp x|=(U*c)/x^2 by dsimp [dp]; rw [abs_mul,abs_div,abs_neg,
        abs_of_pos up,abs_of_pos cp,abs_of_nonneg (sq_nonneg x)]; ring]
      apply (div_le_div_iff₀ (by positivity : 0<4*(P:ℝ)) (sq_pos_of_ne_zero (xp hx).ne')).mpr
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge far) pp.le]
    have bound' := discrete_curvature_test pm f p dp cf lp df d2 cd bound lower (Or.inr sign)
    have hroot : Real.sqrt lam=1/(2*Real.sqrt (P:ℝ)) := by
      dsimp [lam]
      rw [Real.sqrt_div (by norm_num),Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    change ‖∑ n∈Icc P m,cisPhase (f n)‖ ≤ _
    refine bound'.trans ?_
    rw [hroot, div_div_eq_mul_div]
    norm_num
    linarith

#print axioms small_slope_zero_mode
#print axioms coarse_large_log
end Fleet687.ClassicalPairs
