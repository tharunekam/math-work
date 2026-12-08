import Mathlib

/-!
A quadratic local approximation for the specialized B-transform. The
radius U^(-2/5) balances the integrated cubic Taylor error U r^4
with the first-derivative tail 1/(U r). The frequency-summed error
U^(2/5) fits both B applications in the required exponent-pair chain.
-/

namespace Fleet687.ClassicalPairs
open Set MeasureTheory Topology

noncomputable def cisPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*(x:ℂ))

private theorem cisPhase_lipschitz (x y : ℝ) : ‖cisPhase x-cisPhase y‖ ≤ |x-y| := by
  have add : cisPhase y*cisPhase (x-y)=cisPhase x := by
    unfold cisPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have unit : ‖cisPhase y‖=1 := by
    unfold cisPhase
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  calc
    _ = ‖cisPhase y*(cisPhase (x-y)-1)‖ := by rw [mul_sub, mul_one, add]
    _ ≤ |x-y| := by
      rw [norm_mul,unit,one_mul]
      simpa [cisPhase,Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

noncomputable def quadraticAt (f : ℝ → ℝ) (z x : ℝ) : ℝ :=
  f z + deriv f z*(x-z) + iteratedDeriv 2 f z * (x-z)^2/2

theorem quadratic_cubic_error (f : ℝ → ℝ) {z x r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hx : x ∈ Icc (z-r) (z+r))
    (smooth : ∀ v ∈ Icc (z-r) (z+r), ContDiffAt ℝ 3 f v)
    (third : ∀ v ∈ Icc (z-r) (z+r), |iteratedDeriv 3 f v| ≤ M) :
    |f x-quadraticAt f z x| ≤ M*r^3/6 := by
  by_cases eq : z=x
  · subst x
    simpa [quadraticAt] using (show 0 ≤ M*r^3/6 by positivity)
  have center : z ∈ Icc (z-r) (z+r) := ⟨by linarith,by linarith⟩
  have sub : uIcc z x ⊆ Icc (z-r) (z+r) := by
    intro v hv
    rcases le_total z x with h | h
    · rw [uIcc_of_le h] at hv
      exact ⟨center.1.trans hv.1,hv.2.trans hx.2⟩
    · rw [uIcc_of_ge h] at hv
      exact ⟨hx.1.trans hv.1,hv.2.trans center.2⟩
  have c : ContDiffOn ℝ 3 f (uIcc z x) := fun v hv ↦ (smooth v (sub hv)).contDiffWithinAt
  obtain ⟨w,hw,rem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) eq c
  have hw' : w ∈ uIcc z x := ⟨hw.1.le,hw.2.le⟩
  have c1 := iteratedDerivWithin_eq_iteratedDeriv (n:=1) (uniqueDiffOn_uIcc eq)
    ((smooth z center).of_le (by norm_num)) (left_mem_uIcc : z ∈ uIcc z x)
  have c2 := iteratedDerivWithin_eq_iteratedDeriv (n:=2) (uniqueDiffOn_uIcc eq)
    ((smooth z center).of_le (by norm_num)) (left_mem_uIcc : z ∈ uIcc z x)
  have poly : taylorWithinEval f 2 (uIcc z x) z x = quadraticAt f z x := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ,quadraticAt,c1,c2,iteratedDeriv_one,smul_eq_mul] <;> ring
  rw [poly] at rem
  have dist : |x-z| ≤ r := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have m := mul_le_mul (third w (sub hw')) (pow_le_pow_left₀ (abs_nonneg _) dist 3)
    (by positivity) hM
  calc
    _ = |iteratedDeriv 3 f w|*|x-z|^3/6 := by
      rw [rem]
      norm_num [abs_div,abs_mul,abs_pow,Nat.factorial]
    _ ≤ _ := div_le_div_of_nonneg_right m (by norm_num)

theorem local_quadratic_integral (f : ℝ → ℝ) {U z r M : ℝ}
    (hU : 0 ≤ U) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (smooth : ∀ v ∈ Icc (z-r) (z+r), ContDiffAt ℝ 3 f v)
    (third : ∀ v ∈ Icc (z-r) (z+r), |iteratedDeriv 3 f v| ≤ M) :
    ‖∫ x in z-r..z+r, cisPhase (U*f x)-cisPhase (U*quadraticAt f z x)‖ ≤
      M*U*r^4/3 := by
  have endpoints : z-r ≤ z+r := by linarith
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=z-r) (b:=z+r) (C:=U*(M*r^3/6))
    (f:=fun x ↦ cisPhase (U*f x)-cisPhase (U*quadraticAt f z x)) (fun x hx ↦ by
      rw [uIoc_of_le endpoints] at hx
      have cubic := quadratic_cubic_error f hr hM (show x ∈ Icc (z-r) (z+r) from ⟨hx.1.le,hx.2⟩)
        smooth third
      calc
        _ ≤ |U*f x-U*quadraticAt f z x| := cisPhase_lipschitz _ _
        _ = U*|f x-quadraticAt f z x| := by rw [← mul_sub,abs_mul,abs_of_nonneg hU]
        _ ≤ _ := mul_le_mul_of_nonneg_left cubic hU)
  rw [abs_of_nonneg (sub_nonneg.mpr endpoints)] at bound
  calc
    _ ≤ U*(M*r^3/6)*((z+r)-(z-r)) := bound
    _ = _ := by ring

theorem stationary_radius_powers {U : ℝ} (hU : 0<U) :
    U*(U^(-(2:ℝ)/5))^4 = U^(-(3:ℝ)/5) ∧
    1/(U*U^(-(2:ℝ)/5)) = U^(-(3:ℝ)/5) := by
  have p4 : (U^(-(2:ℝ)/5))^4=U^((-(2:ℝ)/5)*4) := by
    rw [Real.rpow_mul hU.le]
    norm_num
  have prod (s : ℝ) : U*U^s=U^(1+s) := by rw [Real.rpow_add hU,Real.rpow_one]
  constructor
  · rw [p4,prod]
    norm_num
  · rw [prod, one_div, ← Real.rpow_neg hU.le]
    norm_num

theorem coarse_B_exponent_margins :
    (1:ℝ)/4+27/164-2/5=3/205 ∧
    (27:ℝ)/82-(55/82)*(2/5)=5/82 := by norm_num

theorem coarse_B_large_scale {T P : ℝ} (hT : 1 ≤ T) (scale : Real.sqrt T ≤ P) :
    T^((2:ℝ)/5) ≤ Real.sqrt P*T^((27:ℝ)/164) := by
  have tp : 0<T := by linarith
  have root : T^((1:ℝ)/4) ≤ Real.sqrt P := by
    calc
      _ = Real.sqrt (Real.sqrt T) := by
        rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul tp.le]
        norm_num
      _ ≤ _ := Real.sqrt_le_sqrt scale
  calc
    _ ≤ T^((1:ℝ)/4+27/164) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T^((1:ℝ)/4)*T^((27:ℝ)/164) := Real.rpow_add tp _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right root (by positivity)

theorem coarse_B_shifted_height {T P h : ℝ} (hT : 1 ≤ T) (hp : 0<P)
    (hh : 0 ≤ h) (shift : h ≤ P/T^((27:ℝ)/82)) :
    (h*T/P)^((2:ℝ)/5) ≤ T^((11:ℝ)/41) ∧ T^((11:ℝ)/41) ≤ T^((27:ℝ)/82) := by
  have tp : 0<T := by linarith
  have powpos : 0<T^((27:ℝ)/82) := Real.rpow_pos_of_pos tp _
  have height : h*T/P ≤ T^((55:ℝ)/82) := by
    calc
      _ ≤ (P/T^((27:ℝ)/82))*T/P := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right shift tp.le) hp.le
      _ = T/T^((27:ℝ)/82) := by field_simp [hp.ne',powpos.ne'] <;> ring
      _ = T^((1:ℝ)-27/82) := by rw [Real.rpow_sub tp,Real.rpow_one]
      _ = _ := by norm_num
  constructor
  · calc
      _ ≤ (T^((55:ℝ)/82))^((2:ℝ)/5) := Real.rpow_le_rpow (by positivity) height (by norm_num)
      _ = _ := by rw [←Real.rpow_mul tp.le]; norm_num
  · exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

#print axioms local_quadratic_integral
#print axioms stationary_radius_powers
end Fleet687.ClassicalPairs
