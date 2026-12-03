import OMAStatements.S_mo_393297
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Complete proof of the counterexample statement proposed by @marcusbuffett in
lefttosolve2/open-math-agents#159007. Statement and scalar counterexample
direction credit: @marcusbuffett. Explicit smooth witnesses and formal proof
prepared by the tharunekam w03 research lane.

Source: https://mathoverflow.net/questions/393297
Scope: the displayed fixed-horizon estimate (T=4), not a corrected local theorem
with a sufficiently small selectable time horizon.
-/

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

/-!
Integral estimates for MO393297.  Assemble after the unchanged pending statement
by @marcusbuffett and the `Mo393297Proof.input` / `output` construction fragment.
This fragment contains no new statement admission and no claim of source novelty.
-/

namespace Mo393297Proof

open MeasureTheory Set OMA.S_mo_393297

theorem spaceL2_input_eq_transition (t : ℝ) :
    spaceL2 input t = Real.smoothTransition t := by
  unfold spaceL2 input
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  exact Real.sqrt_sq (Real.smoothTransition.nonneg t)

theorem spaceL2_input_nonneg (t : ℝ) : 0 ≤ spaceL2 input t := by
  exact Real.sqrt_nonneg _

theorem spaceL2_input_le_one (t : ℝ) : spaceL2 input t ≤ 1 := by
  rw [spaceL2_input_eq_transition]
  exact Real.smoothTransition.le_one t

theorem spaceL2_input_eq_one {t : ℝ} (ht : 1 ≤ t) :
    spaceL2 input t = 1 := by
  rw [spaceL2_input_eq_transition]
  exact Real.smoothTransition.one_of_one_le ht

theorem spaceL2_output_nonneg (t : ℝ) : 0 ≤ spaceL2 output t := by
  exact Real.sqrt_nonneg _

theorem spaceL2_output_le_two (t : ℝ) : spaceL2 output t ≤ 2 := by
  have hc : Continuous (fun x : ℝ => (output t x) ^ 2) := by
    unfold output
    exact (continuous_const.mul (Real.smoothTransition.continuous.comp
      (continuous_const.sub continuous_id))).pow 2
  change Real.sqrt (∫ x in (0 : ℝ)..1, (output t x) ^ 2) ≤ 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  calc
    (∫ x in (0 : ℝ)..1, (output t x) ^ 2)
        ≤ ∫ _ in (0 : ℝ)..1, (4 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hc.intervalIntegrable 0 1) intervalIntegrable_const
      intro x _hx
      have h0 := output_nonneg t x
      have h2 := output_le_two t x
      nlinarith
    _ = (2 : ℝ) ^ 2 := by norm_num

theorem spaceL2_output_eq_two {t : ℝ} (ht : 2 ≤ t) :
    spaceL2 output t = 2 := by
  have hi : (∫ x in (0 : ℝ)..1, (output t x) ^ 2) = 4 := by
    calc
      (∫ x in (0 : ℝ)..1, (output t x) ^ 2)
          = ∫ _ in (0 : ℝ)..1, (4 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        have htx : 1 ≤ t - x := by linarith [hx.2]
        simp only [output, Real.smoothTransition.one_of_one_le htx, mul_one]
        norm_num
      _ = 4 := by norm_num
  change Real.sqrt (∫ x in (0 : ℝ)..1, (output t x) ^ 2) = 2
  rw [hi]
  convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1
  norm_num

theorem boundaryL2_input_nonneg : 0 ≤ boundaryL2 input := by
  exact Real.sqrt_nonneg _

theorem boundaryL2_input_le_two : boundaryL2 input ≤ 2 := by
  have hc : Continuous (fun t : ℝ => (input t 1) ^ 2) := by
    exact Real.smoothTransition.continuous.pow 2
  change Real.sqrt (∫ t in (0 : ℝ)..4, (input t 1) ^ 2) ≤ 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  calc
    (∫ t in (0 : ℝ)..4, (input t 1) ^ 2)
        ≤ ∫ _ in (0 : ℝ)..4, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hc.intervalIntegrable 0 4) intervalIntegrable_const
      intro t _ht
      have h0 := input_nonneg t 1
      have h1 := input_le_one t 1
      nlinarith
    _ = (2 : ℝ) ^ 2 := by norm_num

theorem boundaryL2_output_nonneg : 0 ≤ boundaryL2 output := by
  exact Real.sqrt_nonneg _

theorem two_le_boundaryL2_output : 2 ≤ boundaryL2 output := by
  have hc : Continuous (fun t : ℝ => (output t 1) ^ 2) := by
    unfold output
    exact (continuous_const.mul (Real.smoothTransition.continuous.comp
      (continuous_id.sub continuous_const))).pow 2
  have hi : (∫ t in (2 : ℝ)..3, (output t 1) ^ 2) = 4 := by
    calc
      (∫ t in (2 : ℝ)..3, (output t 1) ^ 2)
          = ∫ _ in (2 : ℝ)..3, (4 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        have ht1 : 1 ≤ t - 1 := by linarith [ht.1]
        simp only [output, Real.smoothTransition.one_of_one_le ht1, mul_one]
        norm_num
      _ = 4 := by norm_num
  have hmono :
      (∫ t in (2 : ℝ)..3, (output t 1) ^ 2)
        ≤ ∫ t in (0 : ℝ)..4, (output t 1) ^ 2 := by
    apply intervalIntegral.integral_mono_interval
      (by norm_num) (by norm_num) (by norm_num)
      (Filter.Eventually.of_forall (fun t : ℝ => sq_nonneg (output t 1)))
      (hc.intervalIntegrable 0 4)
  change 2 ≤ Real.sqrt (∫ t in (0 : ℝ)..4, (output t 1) ^ 2)
  apply Real.le_sqrt_of_sq_le
  calc
    (2 : ℝ) ^ 2 = 4 := by norm_num
    _ = ∫ t in (2 : ℝ)..3, (output t 1) ^ 2 := hi.symm
    _ ≤ ∫ t in (0 : ℝ)..4, (output t 1) ^ 2 := hmono

end Mo393297Proof

namespace Mo393297Proof

open MeasureTheory Set

/-- A bounded nonnegative function attaining its bound on `(2,3)` has that
essential supremum on `(0,4)`. The finite value is established before `toReal`.
-/
theorem eLpNormEssSup_eq_of_plateau (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf0 : ∀ t, 0 ≤ f t) (hfC : ∀ t, f t ≤ C)
    (hplateau : ∀ t ∈ Ioo (2 : ℝ) 3, f t = C) :
    eLpNormEssSup f (volume.restrict (Ioo (0 : ℝ) 4)) = ENNReal.ofReal C := by
  apply le_antisymm
  · apply eLpNormEssSup_le_of_ae_bound
    refine Filter.Eventually.of_forall ?_
    intro t
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 t)] using hfC t
  · have hsmall : volume.restrict (Ioo (2 : ℝ) 3) ≠ (0 : Measure ℝ) := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      norm_num
    have hae : f =ᵐ[volume.restrict (Ioo (2 : ℝ) 3)] (fun _ => C) := by
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun t ht => hplateau t ht)
    have hvalue : eLpNormEssSup f (volume.restrict (Ioo (2 : ℝ) 3)) =
        ENNReal.ofReal C := by
      rw [eLpNormEssSup_congr_ae hae, eLpNormEssSup_const C hsmall]
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC]
    rw [← hvalue]
    apply eLpNormEssSup_mono_measure
    apply Measure.absolutelyContinuous_of_le
    apply Measure.restrict_mono _ le_rfl
    intro t ht
    constructor <;> linarith [ht.1, ht.2]

theorem time_norm_eq_of_plateau (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf0 : ∀ t, 0 ≤ f t) (hfC : ∀ t, f t ≤ C)
    (hplateau : ∀ t ∈ Ioo (2 : ℝ) 3, f t = C) :
    (eLpNormEssSup f (volume.restrict (Ioo (0 : ℝ) 4))).toReal = C := by
  rw [eLpNormEssSup_eq_of_plateau f C hC hf0 hfC hplateau,
    ENNReal.toReal_ofReal hC]

end Mo393297Proof

namespace Mo393297Proof

open MeasureTheory Set OMA.S_mo_393297

theorem timeLInfSpaceL2_input : timeLInfSpaceL2 input = 1 := by
  apply time_norm_eq_of_plateau (spaceL2 input) 1 (by norm_num)
    spaceL2_input_nonneg spaceL2_input_le_one
  intro t ht
  exact spaceL2_input_eq_one (by linarith [ht.1])

theorem timeLInfSpaceL2_output : timeLInfSpaceL2 output = 2 := by
  apply time_norm_eq_of_plateau (spaceL2 output) 2 (by norm_num)
    spaceL2_output_nonneg spaceL2_output_le_two
  intro t ht
  exact spaceL2_output_eq_two (le_of_lt ht.1)

end Mo393297Proof

open MeasureTheory Set OMA.S_mo_393297 Mo393297Proof

theorem OMA.solution :
    ∃ (y v : ℝ → ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => y p.1 p.2) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => v p.1 p.2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, ∀ x ∈ Ioo (0 : ℝ) 1,
        deriv (fun s => y s x) t + deriv (y t) x = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, y t 0 = 2 * v t 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, y 0 x = 0) ∧
      ∀ M > 0, (1 / 2 : ℝ) * (timeLInfSpaceL2 v + M * boundaryL2 v) <
        timeLInfSpaceL2 y + M * boundaryL2 y := by
  refine ⟨output, input, contDiff_output, contDiff_input, ?_, ?_, ?_, ?_⟩
  · intro t _ht x _hx
    exact transport t x
  · intro t _ht
    exact boundary t
  · intro x hx
    exact initial hx
  · intro M hM
    rw [timeLInfSpaceL2_input, timeLInfSpaceL2_output]
    have hi := mul_le_mul_of_nonneg_left boundaryL2_input_le_two (le_of_lt hM)
    have ho := mul_le_mul_of_nonneg_left two_le_boundaryL2_output (le_of_lt hM)
    nlinarith
