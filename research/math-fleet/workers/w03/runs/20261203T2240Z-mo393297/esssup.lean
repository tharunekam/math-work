import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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

#print axioms Mo393297Proof.eLpNormEssSup_eq_of_plateau
#print axioms Mo393297Proof.time_norm_eq_of_plateau
