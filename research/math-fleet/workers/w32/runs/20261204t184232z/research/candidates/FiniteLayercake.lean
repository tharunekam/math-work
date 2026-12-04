import FormalConjectures.ErdosProblems.«661»

/-!
# Finite strict layer-cake identities for weighted palette research

These identities are a component of the transport argument.
They do not assert the weighted palette or correlated CRT theorem.
-/

open scoped BigOperators MeasureTheory
open MeasureTheory

namespace Fleet661

theorem finite_sum_eq_integral_card_strict_superlevel
    {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a, f a) =
      ∫ t in Set.Ioi (0 : ℝ),
        (((Finset.univ : Finset α).filter (fun a => t < f a)).card : ℝ) := by
  classical
  let : MeasurableSpace α := ⊤
  have hint : Integrable f (Measure.count : Measure α) := Integrable.of_finite
  have hlayer := hint.integral_eq_integral_meas_lt
    (Filter.Eventually.of_forall hf)
  rw [integral_count] at hlayer
  have hcount (t : ℝ) :
      (Measure.count : Measure α).real {a : α | t < f a} =
        (((Finset.univ : Finset α).filter (fun a => t < f a)).card : ℝ) := by
    have hs : {a : α | t < f a} =
        (((Finset.univ : Finset α).filter (fun a => t < f a)) : Set α) := by
      ext a
      simp
    rw [hs]
    simp [measureReal_def]
  calc
    (∑ a, f a) =
        ∫ t in Set.Ioi (0 : ℝ),
          (Measure.count : Measure α).real {a : α | t < f a} := hlayer
    _ = ∫ t in Set.Ioi (0 : ℝ),
        (((Finset.univ : Finset α).filter (fun a => t < f a)).card : ℝ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hcount

theorem finite_sum_sq_eq_integral_card_strict_superlevel
    {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ a, f a ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ),
        (((Finset.univ : Finset α).filter (fun a => t < f a ^ 2)).card : ℝ) := by
  exact finite_sum_eq_integral_card_strict_superlevel
    (fun a => f a ^ 2) (fun a => sq_nonneg (f a))

end Fleet661
