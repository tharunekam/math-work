import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

namespace W868.ResidualMeasure

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

private theorem local_error (A D C : Set Ω) :
    μ.real (A ∩ C) ≤ μ.real (D ∩ C) + μ.real ((A ∩ C) \ D) := by
  have cover : A ∩ C ⊆ (D ∩ C) ∪ ((A ∩ C) \ D) := by
    intro x hx
    by_cases hd : x ∈ D
    · exact Or.inl ⟨hd, hx.2⟩
    · exact Or.inr ⟨hx, hd⟩
  exact (measureReal_mono cover).trans (measureReal_union_le _ _)

theorem transfer_density {A D C G : Set Ω} {p ε : ℝ} (inside : G ⊆ C)
    (positive : 0 < μ.real G)
    (dense : 11 / 12 * μ.real C < μ.real (A ∩ C))
    (loss : μ.real ((A ∩ C) \ D) ≤ ε) (gain : μ.real ((D ∩ C) \ A) ≤ ε)
    (accuracy : 48 * ε ≤ μ.real G)
    (center : μ.real (D ∩ C) = p * μ.real C)
    (joint : μ.real (D ∩ G) = p * μ.real G) :
    7 / 8 * μ.real G < μ.real (A ∩ G) := by
  have order : μ.real G ≤ μ.real C := measureReal_mono inside
  have cpos : 0 < μ.real C := lt_of_lt_of_le positive order
  have first := local_error μ A D C
  rw [center] at first
  have comparison : (43 / 48 : ℝ) * μ.real C < p * μ.real C := by linarith
  have bound : (43 / 48 : ℝ) < p := (mul_lt_mul_iff_left₀ cpos).mp comparison
  have smaller : (D ∩ G) \ A ⊆ (D ∩ C) \ A := by
    intro x hx
    exact ⟨⟨hx.1.1, inside hx.1.2⟩, hx.2⟩
  have second := local_error μ D A G
  rw [joint] at second
  have last : μ.real ((D ∩ G) \ A) ≤ ε := (measureReal_mono smaller).trans gain
  have scaled := mul_lt_mul_of_pos_right bound positive
  linarith

theorem sixfold_mass {G : Set Ω} (A : Fin 6 → Set Ω)
    (measG : MeasurableSet G) (measA : ∀ i, MeasurableSet (A i))
    (dense : ∀ i, 7 / 8 * μ.real G < μ.real (A i ∩ G)) :
    μ.real G / 4 ≤ μ.real (G ∩ ⋂ i, A i) := by
  classical
  have bad : ∀ i, μ.real (G \ A i) ≤ μ.real G / 8 := by
    intro i
    have same : G \ A i = G \ (A i ∩ G) := by ext x; simp
    rw [same, measureReal_sdiff (inter_subset_right : A i ∩ G ⊆ G) ((measA i).inter measG)]
    linarith [dense i]
  have badUnion := measureReal_iUnion_fintype_le (μ := μ) (fun i : Fin 6 => G \ A i)
  have badSum : (∑ i : Fin 6, μ.real (G \ A i)) ≤ ∑ _i : Fin 6, μ.real G / 8 :=
    Finset.sum_le_sum fun i _ => bad i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at badSum
  have cover : G ⊆ (G ∩ ⋂ i, A i) ∪ (⋃ i, G \ A i) := by
    intro x hx
    by_cases all : ∀ i, x ∈ A i
    · exact Or.inl ⟨hx, mem_iInter.mpr all⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp all
      exact Or.inr (mem_iUnion.mpr ⟨i, hx, hi⟩)
  have total := (measureReal_mono (μ := μ) cover).trans (measureReal_union_le _ _)
  linarith

theorem sixfold_positive_of_approximations {G : Set Ω}
    (A C D : Fin 6 → Set Ω) (p : Fin 6 → ℝ) (ε : ℝ)
    (measG : MeasurableSet G) (measA : ∀ i, MeasurableSet (A i))
    (inside : ∀ i, G ⊆ C i) (positive : 0 < μ.real G)
    (dense : ∀ i, 11 / 12 * μ.real (C i) < μ.real (A i ∩ C i))
    (loss : ∀ i, μ.real ((A i ∩ C i) \ D i) ≤ ε)
    (gain : ∀ i, μ.real ((D i ∩ C i) \ A i) ≤ ε)
    (accuracy : 48 * ε ≤ μ.real G)
    (center : ∀ i, μ.real (D i ∩ C i) = p i * μ.real (C i))
    (joint : ∀ i, μ.real (D i ∩ G) = p i * μ.real G) :
    0 < μ.real (G ∩ ⋂ i, A i) := by
  have estimate := sixfold_mass μ A measG measA (fun i =>
    transfer_density μ (inside i) positive (dense i) (loss i) (gain i)
      accuracy (center i) (joint i))
  linarith

end W868.ResidualMeasure

#print axioms W868.ResidualMeasure.transfer_density
#print axioms W868.ResidualMeasure.sixfold_mass
#print axioms W868.ResidualMeasure.sixfold_positive_of_approximations
