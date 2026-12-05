import Mathlib

namespace Erdos19Packing

open Finset

def deletedFiber {n : ℕ} (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (c : Finset (Fin n) → Fin n) (i : Fin n) : Finset (Finset (Fin n)) :=
  (K.erase x).filter fun a => c a = i

def deletedPairColors {n : ℕ} (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (c : Finset (Fin n) → Fin n) : Finset (Fin n) :=
  univ.filter fun i => (deletedFiber K x c i).card = 2

def deletedPairClasses {n : ℕ} (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (c : Finset (Fin n) → Fin n) : Finset (Finset (Finset (Fin n))) :=
  (deletedPairColors K x c).image (deletedFiber K x c)

/-- Deleting one line leaves enough two-member fibers for three-hole
    absorption. Their distinct color names give distinct disjoint classes. -/
theorem deleted_pair_classes {n H : ℕ} (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (c : Finset (Fin n) → Fin n) (hx : x ∈ K)
    (hmin : ∀ i, 2 ≤ (deletedFiber K x c i).card) (cutoff : K.card + H ≤ 3 * n) :
    H < (deletedPairClasses K x c).card ∧
    (deletedPairClasses K x c).card = (deletedPairColors K x c).card ∧
    (∀ g ∈ deletedPairClasses K x c, g ⊆ K.erase x) ∧
    (∀ g ∈ deletedPairClasses K x c, g.card = 2) ∧
    (∀ g ∈ deletedPairClasses K x c, ∀ h ∈ deletedPairClasses K x c,
      g ≠ h → Disjoint g h) := by
  classical
  let S := deletedFiber K x c
  let P := deletedPairColors K x c
  have total : (∑ i : Fin n, (S i).card) = (K.erase x).card := by
    simpa [S, deletedFiber] using
      (sum_card_fiberwise_eq_card_filter (K.erase x) (univ : Finset (Fin n)) c)
  have pairCount : (∑ i : Fin n, if (S i).card = 2 then (1 : ℕ) else 0) = P.card := by
    rw [← sum_filter]
    simp [P, deletedPairColors, S]
  have lower : 3 * n ≤ (K.erase x).card + P.card := by
    calc
      3 * n = ∑ _i : Fin n, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin n, ((S i).card + if (S i).card = 2 then 1 else 0) := by
        apply sum_le_sum
        intro i hi
        have h := hmin i
        change 2 ≤ (S i).card at h
        split_ifs <;> omega
      _ = (K.erase x).card + P.card := by rw [sum_add_distrib, total, pairCount]
  have distinct : (deletedPairClasses K x c).card = P.card := by
    apply card_image_iff.mpr
    intro i hi j hj eqn
    have hi2 : (S i).card = 2 := (mem_filter.mp hi).2
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (S i).card by omega)
    have haj : a ∈ deletedFiber K x c j := by rw [← eqn]; exact ha
    exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp haj).2
  rw [card_erase_of_mem hx] at lower
  have cardK : 0 < K.card := card_pos.mpr ⟨x, hx⟩
  refine ⟨by omega, distinct, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    exact filter_subset _ _
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hi).2
  · intro g hg h hh ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    obtain ⟨j, _, rfl⟩ := mem_image.mp hh
    apply disjoint_left.mpr
    intro a ai aj
    have eqn := (mem_filter.mp ai).2.symm.trans (mem_filter.mp aj).2
    exact ne (congrArg (deletedFiber K x c) eqn)

end Erdos19Packing
