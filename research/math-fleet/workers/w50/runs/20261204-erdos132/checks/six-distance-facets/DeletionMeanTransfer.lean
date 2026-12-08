import ThirteenFrequency

namespace Erdos132.SixColourFacets

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.ScarceColourCover (Plane)

/-- A directed edge with distinct endpoints survives all but two deletions. -/
theorem sum_deleting_edges {α : Type*} [DecidableEq α] (A : Finset α) (F : Finset (α × α))
    (edgeIn : F ⊆ A.offDiag) :
    (∑ v ∈ A, (F.filter fun p => v ≠ p.1 ∧ v ≠ p.2).card) =
      (A.card - 2) * F.card := by
  classical
  have surviving (p : α × α) (mem : p ∈ F) :
      (A.filter fun v => v ≠ p.1 ∧ v ≠ p.2).card = A.card - 2 := by
    obtain ⟨first, second, distinct⟩ := mem_offDiag.mp (edgeIn mem)
    have eq : (A.filter fun v => v ≠ p.1 ∧ v ≠ p.2) = (A.erase p.1).erase p.2 := by
      ext v
      simp [and_left_comm, and_assoc, and_comm]
    rw [eq, card_erase_of_mem (mem_erase.mpr ⟨distinct.symm, second⟩),
      card_erase_of_mem first]
    omega
  calc
    (∑ v ∈ A, (F.filter fun p => v ≠ p.1 ∧ v ≠ p.2).card) =
        ∑ v ∈ A, ∑ p ∈ F, if v ≠ p.1 ∧ v ≠ p.2 then 1 else 0 := by
          apply sum_congr rfl
          intro v _
          rw [card_eq_sum_ones, sum_filter]
    _ = ∑ p ∈ F, ∑ v ∈ A, if v ≠ p.1 ∧ v ≠ p.2 then 1 else 0 := sum_comm
    _ = ∑ _p ∈ F, (A.card - 2) := by
          apply sum_congr rfl
          intro p hp
          rw [← sum_filter, ← card_eq_sum_ones, surviving p hp]
    _ = (A.card - 2) * F.card := by simp [Nat.mul_comm]

theorem sum_deleting_multiplicity (A : Finset Plane) (d : ℝ) :
    (∑ v ∈ A, pairMultiplicity (A.erase v) d) = (A.card - 2) * pairMultiplicity A d := by
  classical
  let F := A.offDiag.filter fun p => dist p.1 p.2 = d
  have deletion (v : Plane) :
      ((A.erase v).offDiag.filter fun p => dist p.1 p.2 = d) =
        F.filter fun p => v ≠ p.1 ∧ v ≠ p.2 := by
    ext ⟨i,j⟩
    simp only [F, mem_filter, mem_offDiag, mem_erase]
    have hᵢ : i ≠ v ↔ v ≠ i := ne_comm
    have hⱼ : j ≠ v ↔ v ≠ j := ne_comm
    tauto
  have twice : 2 * (∑ v ∈ A, pairMultiplicity (A.erase v) d) =
      2 * ((A.card - 2) * pairMultiplicity A d) := calc
    2 * (∑ v ∈ A, pairMultiplicity (A.erase v) d) =
        ∑ v ∈ A, 2 * pairMultiplicity (A.erase v) d := Finset.mul_sum _ _ _
    _ = ∑ v ∈ A, (F.filter fun p => v ≠ p.1 ∧ v ≠ p.2).card := by
          apply sum_congr rfl
          intro v _
          rw [ThirteenFrequency.twice_frequency, deletion]
    _ = (A.card - 2) * F.card := by
          convert sum_deleting_edges A F (filter_subset _ _) using 1 <;>
            first | rfl | (apply sum_congr rfl; intro v hv; congr 1; ext p; simp only [mem_filter])
    _ = (A.card - 2) * (2 * pairMultiplicity A d) := by rw [ThirteenFrequency.twice_frequency]
    _ = 2 * ((A.card - 2) * pairMultiplicity A d) := Nat.mul_left_comm _ _ _
  omega

/-- There is a deletion on each side of the mean for every fixed distance. -/
theorem deletion_mean_witnesses (A : Finset Plane) (ne : A.Nonempty) (d : ℝ) :
    (∃ v ∈ A, A.card * pairMultiplicity (A.erase v) d ≤ (A.card-2)*pairMultiplicity A d) ∧
    (∃ v ∈ A, (A.card-2)*pairMultiplicity A d ≤ A.card * pairMultiplicity (A.erase v) d) := by
  classical
  let f := fun v => pairMultiplicity (A.erase v) d
  have total : ∑ v ∈ A, f v = (A.card-2)*pairMultiplicity A d :=
    sum_deleting_multiplicity A d
  obtain ⟨lo, hlo, minimal⟩ := exists_min_image A f ne
  obtain ⟨hi, hhi, maximal⟩ := exists_max_image A f ne
  constructor
  · refine ⟨lo, hlo, ?_⟩
    calc A.card * f lo = ∑ _v ∈ A, f lo := by simp
         _ ≤ ∑ v ∈ A, f v := sum_le_sum minimal
         _ = _ := total
  · refine ⟨hi, hhi, ?_⟩
    calc (A.card-2)*pairMultiplicity A d = ∑ v ∈ A, f v := total.symm
         _ ≤ ∑ _v ∈ A, f hi := sum_le_sum maximal
         _ = A.card * f hi := by simp

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.sum_deleting_multiplicity
#print axioms Erdos132.SixColourFacets.deletion_mean_witnesses
