import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Smooth transport construction for https://mathoverflow.net/questions/393297.
@marcusbuffett proposed the problem statement and the scalar counterexample
direction in PR159007.
-/

namespace Mo393297Proof

noncomputable def input (t _x : ℝ) : ℝ := Real.smoothTransition t

noncomputable def output (t x : ℝ) : ℝ := 2 * Real.smoothTransition (t - x)

theorem transition_nonneg (t : ℝ) : 0 ≤ Real.smoothTransition t :=
  Real.smoothTransition.nonneg t

theorem transition_le_one (t : ℝ) : Real.smoothTransition t ≤ 1 :=
  Real.smoothTransition.le_one t

theorem transition_eq_zero {t : ℝ} (ht : t ≤ 0) : Real.smoothTransition t = 0 :=
  Real.smoothTransition.zero_of_nonpos ht

theorem transition_eq_one {t : ℝ} (ht : 1 ≤ t) : Real.smoothTransition t = 1 :=
  Real.smoothTransition.one_of_one_le ht

theorem input_nonneg (t x : ℝ) : 0 ≤ input t x := transition_nonneg t

theorem input_le_one (t x : ℝ) : input t x ≤ 1 := transition_le_one t

theorem input_eq_zero {t : ℝ} (ht : t ≤ 0) (x : ℝ) : input t x = 0 :=
  transition_eq_zero ht

theorem input_eq_one {t : ℝ} (ht : 1 ≤ t) (x : ℝ) : input t x = 1 :=
  transition_eq_one ht

theorem output_nonneg (t x : ℝ) : 0 ≤ output t x :=
  mul_nonneg zero_le_two (transition_nonneg (t - x))

theorem output_le_two (t x : ℝ) : output t x ≤ 2 := by
  simpa only [output, mul_one] using
    mul_le_mul_of_nonneg_left (transition_le_one (t - x)) (show (0 : ℝ) ≤ 2 from zero_le_two)

theorem output_eq_zero {t x : ℝ} (h : t ≤ x) : output t x = 0 := by
  simp only [output, transition_eq_zero (sub_nonpos.mpr h), mul_zero]

theorem output_eq_two {t x : ℝ} (h : 1 ≤ t - x) : output t x = 2 := by
  simp only [output, transition_eq_one h, mul_one]

theorem contDiff_input :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => input p.1 p.2) :=
  Real.smoothTransition.contDiff.comp contDiff_fst

theorem contDiff_output :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => output p.1 p.2) :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_snd))

theorem hasDerivAt_transition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable_one t).hasDerivAt

theorem hasDerivAt_output_time (t x : ℝ) :
    HasDerivAt (fun s => output s x) (2 * deriv Real.smoothTransition (t - x)) t := by
  have h := (hasDerivAt_transition (t - x)).comp t ((hasDerivAt_id t).sub_const x)
  simpa only [output, Function.comp_apply, id_eq, mul_one] using! h.const_mul 2

theorem hasDerivAt_output_space (t x : ℝ) :
    HasDerivAt (output t) (-(2 * deriv Real.smoothTransition (t - x))) x := by
  have h := (hasDerivAt_transition (t - x)).comp x ((hasDerivAt_id x).const_sub t)
  simpa only [output, Function.comp_apply, id_eq, mul_neg_one, mul_neg, mul_one] using!
    h.const_mul 2

theorem transport (t x : ℝ) :
    deriv (fun s => output s x) t + deriv (output t) x = 0 := by
  rw [(hasDerivAt_output_time t x).deriv, (hasDerivAt_output_space t x).deriv]
  exact add_neg_cancel _

theorem boundary (t : ℝ) : output t 0 = 2 * input t 1 := by
  simp only [output, input, sub_zero]

theorem initial {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : output 0 x = 0 :=
  output_eq_zero hx.1

end Mo393297Proof
