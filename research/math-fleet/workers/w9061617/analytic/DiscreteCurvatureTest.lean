import TruncatedPoisson
import IntegerWindowModes
import SecondDerivativeIntegral

namespace Fleet687.ClassicalPairs
open Set Finset MeasureTheory

/-- Converting the endpoint-halved Poisson formula to the closed integer
interval costs at most one unit of error. -/
theorem closed_poisson_error {a b K : ℕ} (ab : a ≤ b) (hK : 0<K)
    (F : ℝ → ℂ) (hF : Continuous F) (p dp : ℝ → ℝ) {M : ℝ} (mK : M ≤ K)
    (pb : ∀ x ∈ uIcc (a:ℝ) b, |p x| ≤ M)
    (df : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt F (Complex.I*(p x:ℂ)*F x) x)
    (hp : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt p (dp x) x)
    (cd : ContinuousOn dp (uIcc (a:ℝ) b)) (unit : ∀ x ∈ uIcc (a:ℝ) b, ‖F x‖=1)
    (sign : (∀ x ∈ uIcc (a:ℝ) b, 0 ≤ dp x) ∨ (∀ x ∈ uIcc (a:ℝ) b, dp x ≤ 0)) :
    ‖(∑ n∈Icc a b,F n) - (windowMode a b F 0 + ∑ n∈range K,
      (windowMode a b F ((n:ℤ)+1)+windowMode a b F (-((n:ℤ)+1))))‖ ≤ 17 := by
  let T := (∑ n∈Ico a b,F n)/2+(∑ n∈Ico a b,F ((n:ℝ)+1))/2
  let B := windowMode a b F 0+∑ n∈range K,
    (windowMode a b F ((n:ℤ)+1)+windowMode a b F (-((n:ℤ)+1)))
  have cut : ‖T-B‖ ≤ 16 := truncated_poisson_window ab hK F hF p dp mK pb df hp cd unit sign
  have ends : ‖(F a+F b)/2‖ ≤ 1 := by
    have tri := norm_add_le (F a) (F b)
    rw [unit a left_mem_uIcc,unit b right_mem_uIcc] at tri
    rw [norm_div]
    norm_num
    linarith
  have trap : (∑ n∈Icc a b,F n)=T+(F a+F b)/2 := by
    simpa only [T,Nat.cast_add,Nat.cast_one] using integer_trapezoid (fun n:ℕ ↦ F n) ab
  change ‖(∑ n∈Icc a b,F n)-B‖ ≤ 17
  rw [trap,show T+(F a+F b)/2-B=(T-B)+(F a+F b)/2 by ring]
  exact (norm_add_le _ _).trans (by linarith)

/-- Second derivative test for every correlated phase arising from finite
differences of log or its B-dual. The slope bound M is intrinsic in these
applications and is at most a constant times P times the curvature. -/
theorem discrete_curvature_test {a b : ℕ} (ab : a ≤ b) (f d dd : ℝ → ℝ)
    (cf : Continuous f) {M lam : ℝ} (lp : 0<lam)
    (df : ∀ x ∈ Icc (a:ℝ) b, HasDerivAt f (d x) x)
    (d2 : ∀ x ∈ Icc (a:ℝ) b, HasDerivAt d (dd x) x)
    (c2 : ContinuousOn dd (Icc (a:ℝ) b)) (pb : ∀ x ∈ Icc (a:ℝ) b, |d x| ≤ M)
    (lower : ∀ x ∈ Icc (a:ℝ) b, lam ≤ |dd x|)
    (sign : (∀ x ∈ Icc (a:ℝ) b, 0 ≤ dd x) ∨ (∀ x ∈ Icc (a:ℝ) b, dd x ≤ 0)) :
    ‖∑ n∈Icc a b,cisPhase (f n)‖ ≤ 17+18*(2*M+5)/Real.sqrt lam := by
  let F := fun x:ℝ ↦ cisPhase (f x)
  let J := windowMode a b F
  let K := ⌈M⌉₊+1
  have ar : (a:ℝ) ≤ b := by exact_mod_cast ab
  have rangeEq : uIcc (a:ℝ) b=Icc (a:ℝ) b := uIcc_of_le ar
  have m0 : 0 ≤ M := (abs_nonneg _).trans (pb a ⟨le_rfl,ar⟩)
  have fc : Continuous F := by unfold F cisPhase; fun_prop
  have unit (x:ℝ) : ‖F x‖=1 := by
    unfold F cisPhase
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have cut := closed_poisson_error ab (show 0<K by dsimp [K]; omega) F fc d dd
    (M:=M) (by dsimp [K]; push_cast; linarith [Nat.le_ceil M]) (by simpa only [rangeEq] using pb)
    (fun x hx ↦ by
      have dF := ((df x (by simpa only [rangeEq] using hx)).ofReal_comp.const_mul Complex.I).cexp
      convert dF using 1 <;> simp [F,cisPhase] <;> ring)
    (by simpa only [rangeEq] using d2) (by simpa only [rangeEq] using c2) (fun x _ ↦ unit x)
    (by simpa only [rangeEq] using sign)
  have mode (k:ℤ) : ‖J k‖ ≤ 18/Real.sqrt lam := by
    let c := 2*Real.pi*(k:ℝ)
    have same : J k=∫ x in (a:ℝ)..b, cisPhase (f x-c*x) := by
      unfold J windowMode
      apply intervalIntegral.integral_congr
      intro x _
      simp only [windowChar,AddCircle.fourier_coe_apply,F,cisPhase,←Complex.exp_add]
      congr 1
      dsimp [c]
      push_cast
      ring
    rw [same]
    have val := second_derivative_integral (fun x ↦ f x-c*x) (fun x ↦ d x-c) dd ar
      (by norm_num : (0:ℝ)<1) lp (fun x hx ↦ by
        simpa using (df x hx).sub ((hasDerivAt_id x).const_mul c))
      (fun x hx ↦ (d2 x hx).sub_const c) c2 lower sign
    simpa only [one_mul] using val
  let t := 18/Real.sqrt lam
  have part : ‖∑ n∈range K, (J ((n:ℤ)+1)+J (-((n:ℤ)+1)))‖ ≤ (K:ℝ)*(2*t) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n∈range K, 2*t := sum_le_sum (fun n _ ↦ (norm_add_le _ _).trans
        (by linarith [mode ((n:ℤ)+1),mode (-((n:ℤ)+1))]))
      _ = _ := by simp
  let W := J 0+∑ n∈range K, (J ((n:ℤ)+1)+J (-((n:ℤ)+1)))
  have full : ‖W‖ ≤ t+(K:ℝ)*(2*t) := (norm_add_le _ _).trans (add_le_add (mode 0) part)
  change ‖(∑ n∈Icc a b, F n)-W‖ ≤ 17 at cut
  have total := (norm_add_le ((∑ n∈Icc a b,F n)-W) W).trans (add_le_add cut full)
  rw [sub_add_cancel] at total
  have upper : (K:ℝ) ≤ M+2 := by dsimp [K]; push_cast; linarith [Nat.ceil_lt_add_one m0]
  refine total.trans (add_le_add_left ?_ 17)
  have root := Real.sqrt_pos.mpr lp
  calc
    t+(K:ℝ)*(2*t)=18*(1+2*(K:ℝ))/Real.sqrt lam := by dsimp [t]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) root.le

#print axioms discrete_curvature_test
end Fleet687.ClassicalPairs
