import Mathlib

noncomputable section

open scoped BigOperators

namespace WastlundGhostColumnShare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contribution from the exact-size strata having j enabled. -/
def marked (r : ℕ) (a : Finset ι → ℂ) (j : ι) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, if j ∈ S then a S else 0

/-- Sum over distinguished columns: every enabled set is counted exactly r times. -/
theorem count (r : ℕ) (a : Finset ι → ℂ) :
    ∑ j, marked r a j =
      (r : ℂ) * ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, a S := by
  classical
  unfold marked
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hc : S.card = r := (Finset.mem_powersetCard.mp hS).2
  simp [← Finset.sum_filter, hc, nsmul_eq_mul]

/-- Relabelling all columns transports the marked sum, using only invariance
of the averaged coefficients at the one degree used by the recurrence. -/
theorem relabel (r : ℕ) (a : Finset ι → ℂ) (e : ι ≃ ι)
    (ha : ∀ S : Finset ι, S.card = r → a (S.map e.toEmbedding) = a S) (j : ι) :
    marked r a j = marked r a (e j) := by
  classical
  unfold marked
  apply Finset.sum_bij (fun S _ => e.finsetCongr S)
  · intro S hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_map _).trans (Finset.mem_powersetCard.mp hS).2⟩
  · intro S _ T _ heq
    exact e.finsetCongr.injective heq
  · intro T hT
    refine ⟨e.symm.finsetCongr T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · exact (Finset.card_map _).trans (Finset.mem_powersetCard.mp hT).2
    · exact e.finsetCongr.apply_symm_apply T
  · intro S hS
    have h := ha S (Finset.mem_powersetCard.mp hS).2
    change (if j ∈ S then a S else 0) =
      if e j ∈ S.map e.toEmbedding then a (S.map e.toEmbedding) else 0
    simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply, h]

/-- For exchangeable averaged strata every fixed column has exactly r/n of
the full coefficient. The existence of j handles n>0 uniformly. -/
theorem fraction (r : ℕ) (a : Finset ι → ℂ)
    (ha : ∀ (e : ι ≃ ι) (S : Finset ι), S.card = r → a (S.map e.toEmbedding) = a S)
    (j : ι) :
    marked r a j = ((r : ℂ) / (Fintype.card ι : ℂ)) *
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, a S := by
  classical
  have same (i : ι) : marked r a i = marked r a j := by
    simpa using relabel r a (Equiv.swap i j) (ha _) i
  have h : (Fintype.card ι : ℂ) * marked r a j =
      (r : ℂ) * ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, a S := calc
    _ = ∑ _i : ι, marked r a j := by simp [nsmul_eq_mul]
    _ = ∑ i, marked r a i := Finset.sum_congr rfl (fun i _ => (same i).symm)
    _ = _ := count r a
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hne]
  linear_combination h

end WastlundGhostColumnShare
