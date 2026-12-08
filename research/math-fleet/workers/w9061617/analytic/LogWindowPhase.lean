import SharpPoissonWindow
import CoarseStationaryPhase

namespace Fleet687.ClassicalPairs
open Set Filter Topology MeasureTheory

noncomputable def logWindowPhase (c : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  c*Real.log x-k*x

noncomputable def windowLog (c x : ℝ) : ℂ :=
  cisPhase ((2*Real.pi)*(c*Real.log (max (1/2) x)))

theorem logWindow_derivative {c x : ℝ} (hx : 0<x) (k : ℤ) :
    HasDerivAt (logWindowPhase c k) (c/x-k) x := by
  simpa [logWindowPhase,div_eq_mul_inv] using
    ((Real.hasDerivAt_log hx.ne').const_mul c).sub ((hasDerivAt_id x).const_mul (k:ℝ))

theorem logWindow_second {c x : ℝ} (hx : 0<x) (k : ℤ) :
    HasDerivAt (fun y:ℝ ↦ c/y-k) (-c/x^2) x := by
  convert (((hasDerivAt_const x c).div (hasDerivAt_id x) hx.ne').sub_const (k:ℝ)) using 1 <;> simp

theorem windowLog_continuous (c : ℝ) : Continuous (windowLog c) := by
  have h : Continuous (fun x:ℝ ↦ Real.log (max (1/2) x)) :=
    (continuous_const.max continuous_id).log (fun x ↦
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ x)).ne')
  unfold windowLog cisPhase
  fun_prop

theorem windowLog_norm (c x : ℝ) : ‖windowLog c x‖=1 := by
  unfold windowLog cisPhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem windowLog_derivative {c x : ℝ} (hx : 1/2<x) :
    HasDerivAt (windowLog c) (Complex.I*(((2*Real.pi)*(c/x):ℝ):ℂ)*windowLog c x) x := by
  have xp : 0<x := by linarith
  have localEq : windowLog c =ᶠ[nhds x] (fun y ↦ cisPhase ((2*Real.pi)*(c*Real.log y))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [windowLog, max_eq_right hy.le]
  have d := (((((Real.hasDerivAt_log xp.ne').const_mul c).const_mul
    (2*Real.pi)).ofReal_comp).const_mul Complex.I).cexp
  have same : windowLog c x=cisPhase ((2*Real.pi)*(c*Real.log x)) := localEq.eq_of_nhds
  rw [same]
  refine HasDerivAt.congr_of_eventuallyEq ?_ localEq
  convert d using 1 <;> simp only [cisPhase,div_eq_mul_inv,Complex.ofReal_mul] <;> ring

theorem mode_integral_log {P m : ℕ} (left : 1 ≤ P) (pm : P ≤ m) (c : ℝ) (k : ℤ) :
    windowMode P m (windowLog c) k =
      ∫ x in (P:ℝ)..(m:ℝ), cisPhase ((2*Real.pi)*logWindowPhase c k x) := by
  unfold windowMode
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by exact_mod_cast pm)] at hx
  have xh : (1/2:ℝ) ≤ x := by
    have : (1:ℝ) ≤ P := by exact_mod_cast left
    linarith [hx.1]
  simp only [windowChar,AddCircle.fourier_coe_apply,windowLog,cisPhase,
    logWindowPhase,max_eq_right xh,←Complex.exp_add]
  congr 1
  push_cast
  ring

#print axioms mode_integral_log
end Fleet687.ClassicalPairs
