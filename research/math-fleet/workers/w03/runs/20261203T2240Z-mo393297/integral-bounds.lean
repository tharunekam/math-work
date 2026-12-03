import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
