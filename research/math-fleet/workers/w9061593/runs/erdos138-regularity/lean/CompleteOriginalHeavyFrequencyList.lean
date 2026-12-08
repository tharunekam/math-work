import CubicInverseCore
import Mathlib.Data.Fintype.EquivFin

open Finset OMA.AP4Counting
open scoped BigOperators

namespace E138Regularity.CompleteHeavyChart

noncomputable def heavyFrequencies {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (threshold : ℝ) : Finset (AddChar G ℂ) := by
  classical
  exact Finset.univ.filter fun χ => threshold ≤ ‖fourierCoeff f χ‖

/-- Parseval bounds the complete set of actual heavy Fourier coefficients for each original section. -/
theorem full_heavy_budget {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (bounded : ∀ x, ‖f x‖ ≤ 1) {threshold : ℝ} (nonnegative : 0 ≤ threshold) :
    ((heavyFrequencies f threshold).card : ℝ) * threshold^2 ≤ 1 := by
  classical
  have point (χ) (hχ : χ ∈ heavyFrequencies f threshold) : threshold^2 ≤ Complex.normSq (fourierCoeff f χ) := by
    have h : threshold ≤ ‖fourierCoeff f χ‖ := by simpa [heavyFrequencies] using hχ
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ nonnegative h 2
  calc
    _ = ∑ _χ ∈ heavyFrequencies f threshold, threshold^2 := by simp
    _ ≤ ∑ χ ∈ heavyFrequencies f threshold, Complex.normSq (fourierCoeff f χ) := Finset.sum_le_sum point
    _ ≤ ∑ χ, Complex.normSq (fourierCoeff f χ) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun χ _ _ => Complex.normSq_nonneg _)
    _ ≤ _ := fourier_mass_le_one f bounded

/-- Pad a complete finite list of genuine outputs to a fixed size and place an originally
prescribed one in its first position. No extra label can be introduced by padding. -/
theorem complete_list_with_first {A : Type*} (S : Finset A) (a : A) (ha : a ∈ S)
    {k : ℕ} (capacity : S.card ≤ k) :
    ∃ (positive : 0 < k) (f : Fin k → A), f ⟨0,positive⟩ = a ∧
      ∀ v, v ∈ S ↔ ∃ j, f j = v := by
  classical
  have pos : 0 < k := (Finset.card_pos.mpr ⟨a, ha⟩).trans_le capacity
  let e := Fintype.equivFin (↥S)
  have cap : Fintype.card (↥S) ≤ k := by simpa using capacity
  let g (j : Fin k) : A := if h : j.val < Fintype.card (↥S) then (e.symm ⟨j.val,h⟩).val else a
  have all (v : A) : v ∈ S ↔ ∃ j, g j = v := by
    constructor
    · intro hv
      let v' : (↥S) := ⟨v,hv⟩
      refine ⟨⟨(e v').val,(e v').isLt.trans_le cap⟩,?_⟩
      simp [g, (e v').isLt, v']
    · rintro ⟨j,rfl⟩
      by_cases hj : j.val < Fintype.card (↥S)
      · simpa only [g,dif_pos hj] using (e.symm ⟨j.val,hj⟩).property
      · simpa only [g,dif_neg hj] using ha
  obtain ⟨i, hi⟩ := (all a).mp ha
  let perm : Fin k ≃ Fin k := Equiv.swap ⟨0,pos⟩ i
  refine ⟨pos, fun j => g (perm j), ?_, ?_⟩
  · simpa [perm] using hi
  · intro v
    constructor
    · intro hv
      obtain ⟨j,hj⟩ := (all v).mp hv
      exact ⟨perm.symm j, by simpa only [Equiv.apply_symm_apply] using hj⟩
    · rintro ⟨j,hj⟩
      exact (all v).mpr ⟨perm j,hj⟩

noncomputable def respectedQuads {I Z V : Type*} [Fintype Z] [AddCommGroup Z] [AddCommGroup V]
    (F : I → Z → V) : Finset (Fin 4 → Z) := by
  classical
  exact Finset.univ.filter fun q => q 0 + q 1 = q 2 + q 3 ∧
    ∀ i, F i (q 0) + F i (q 1) = F i (q 2) + F i (q 3)

/-- The very same weighted quadruples respected by ALL vector rows survive any single scalar
compression, so the analytic lower bound for the joint graph transfers without another power. -/
theorem weighted_quadruples_survive_projection {I Z V W : Type*}
    [Fintype Z] [AddCommGroup Z] [AddCommGroup V] [AddCommGroup W]
    (F : I → Z → V) (L : V →+ W) (w : (Fin 4 → Z) → ℝ) (positive : ∀ q, 0 ≤ w q) :
    (∑ q ∈ respectedQuads F, w q) ≤ ∑ q ∈ respectedQuads (fun i x => L (F i x)), w q := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    simp only [respectedQuads, mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨hq.1, ?_⟩
    intro i
    simpa only [map_add] using congrArg L (hq.2 i)
  · exact fun q _ _ => positive q

end E138Regularity.CompleteHeavyChart
