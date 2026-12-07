import Mathlib

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostPartition

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- The exact cheap set is a finite-valued observation with discrete target. -/
abbrev MeasurableClassifier (φ : X → Finset ι) : Prop :=
  @Measurable X (Finset ι) _ ⊤ φ

/-- Separate all exact strata with d cheap labels from the event with at
least d+1 such labels. A statistic vanishing below d has no other term. -/
theorem partition (μ : Measure X) (φ : X → Finset ι)
    (hφ : MeasurableClassifier φ) (d : ℕ) (Y : X → ℂ)
    (hY : Integrable Y μ) (hsmall : ∀ x, (φ x).card < d → Y x = 0) :
    (∫ x, Y x ∂μ) =
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard d,
        ∫ x in {x | φ x = S}, Y x ∂μ) +
      ∫ x in {x | d + 1 ≤ (φ x).card}, Y x ∂μ := by
  classical
  let fiber (S : Finset ι) : Set X := {x | φ x = S}
  let large : Set X := {x | d + 1 ≤ (φ x).card}
  let strata := (Finset.univ : Finset ι).powersetCard d
  have hf (S : Finset ι) : MeasurableSet (fiber S) :=
    @hφ ({S} : Set (Finset ι)) trivial
  have hl : MeasurableSet large :=
    @hφ {S : Finset ι | d + 1 ≤ S.card} trivial
  have hi (S : Finset ι) : Integrable ((fiber S).indicator Y) μ :=
    hY.indicator (hf S)
  have sum_integral (t : Finset (Finset ι)) :
      Integrable (fun x => ∑ S ∈ t, (fiber S).indicator Y x) μ ∧
      (∫ x, ∑ S ∈ t, (fiber S).indicator Y x ∂μ) =
        ∑ S ∈ t, ∫ x in fiber S, Y x ∂μ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert S t hS ih =>
      simp only [Finset.sum_insert hS]
      refine ⟨(hi S).add ih.1, ?_⟩
      rw [integral_add (hi S) ih.1, integral_indicator (hf S), ih.2]
  have split (x : X) :
      (∑ S ∈ strata, (fiber S).indicator Y x) + large.indicator Y x = Y x := by
    by_cases heq : (φ x).card = d
    · have hmem : φ x ∈ strata := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, heq⟩
      have hlarge : x ∉ large := by
        change ¬ d + 1 ≤ (φ x).card
        omega
      rw [Finset.sum_eq_single_of_mem (φ x) hmem]
      · simp [fiber, hlarge]
      · intro S _ hne
        have hout : x ∉ fiber S := Ne.symm hne
        simp [hout]
    · have hz : (∑ S ∈ strata, (fiber S).indicator Y x) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hc : S.card = d := (Finset.mem_powersetCard.mp hS).2
        have hout : x ∉ fiber S := fun h => heq ((congrArg Finset.card h).trans hc)
        simp [hout]
      rw [hz, zero_add]
      by_cases hlo : (φ x).card < d
      · have hlarge : x ∉ large := by
          change ¬ d + 1 ≤ (φ x).card
          omega
        simp [hlarge, hsmall x hlo]
      · have hlarge : x ∈ large := by
          change d + 1 ≤ (φ x).card
          omega
        simp [hlarge]
  calc
    (∫ x, Y x ∂μ) =
        ∫ x, (∑ S ∈ strata, (fiber S).indicator Y x) + large.indicator Y x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (split x).symm)
    _ = _ := by
      rw [integral_add (sum_integral strata).1 (hY.indicator hl),
        (sum_integral strata).2, integral_indicator hl]

/-- For a bounded statistic the omitted term is at most the probability of
the event with at least d+1 cheap labels. This also holds for finite measures. -/
theorem remainder_norm_le (μ : Measure X) [IsFiniteMeasure μ]
    (φ : X → Finset ι) (d : ℕ) (Y : X → ℂ) (hY : ∀ x, ‖Y x‖ ≤ 1) :
    ‖∫ x in {x | d + 1 ≤ (φ x).card}, Y x ∂μ‖ ≤
      μ.real {x | d + 1 ≤ (φ x).card} := by
  calc
    _ ≤ 1 * μ.real {x | d + 1 ≤ (φ x).card} := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      intro x _
      exact hY x
    _ = _ := one_mul _

end WastlundGhostPartition
