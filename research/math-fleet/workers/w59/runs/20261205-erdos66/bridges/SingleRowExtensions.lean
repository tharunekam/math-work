import DyadicCount
import Mathlib.Data.Finset.Card

/-! All values attainable on one ordered-sum row after fixing an initial segment. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates

private noncomputable def eligibleOffsets (F : Set ℕ) (s : ℕ) : Finset ℕ :=
  (range (s + 1)).filter fun j => s - j ∈ F

private theorem mem_eligible (F : Set ℕ) (s j : ℕ) :
    j ∈ eligibleOffsets F s ↔ j ≤ s ∧ s - j ∈ F := by
  simp only [eligibleOffsets, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private theorem eligible_card (F : Set ℕ) (s : ℕ) :
    (eligibleOffsets F s).card = ((range (s+1)).filter fun i => i ∈ F).card := by
  classical
  refine Finset.card_bij (fun i _ => s-i) ?_ ?_ ?_
  · intro i hi
    have h := (mem_eligible F s i).mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.2⟩
  · intro i hi j hj he
    have hi' := ((mem_eligible F s i).mp hi).1
    have hj' := ((mem_eligible F s j).mp hj).1
    change s-i = s-j at he
    omega
  · intro b hb
    obtain ⟨hbr, hbF⟩ := Finset.mem_filter.mp hb
    have hbs := Finset.mem_range.mp hbr
    have he : s - (s-b) = b := by omega
    refine ⟨s-b, (mem_eligible F s _).mpr ⟨by omega, ?_⟩, he⟩
    rwa [he]

private theorem mem_old_iff {A F : Set ℕ} {H i : ℕ}
    (hp : A ∩ Set.Iio H = F) (hi : i < H) : i ∈ A ↔ i ∈ F := by
  constructor
  · intro ha
    rw [← hp]
    exact ⟨ha, hi⟩
  · intro hf
    rw [← hp] at hf
    exact hf.1

/-- At row H+s with s<H, every selected old partner up to s may have its
own distinct new partner. Every corresponding even increment is attainable. -/
theorem single_row_extension_iff (F : Set ℕ) (H s r : ℕ)
    (hF : F ⊆ Set.Iio H) (hs : s < H) :
    (∃ A : Set ℕ, A ∩ Set.Iio H = F ∧ sumRep A (H+s) = r) ↔
      ∃ k ≤ ((range (s+1)).filter fun i => i ∈ F).card, r = sumRep F (H+s) + 2*k := by
  classical
  have hits_mem (A : Set ℕ) (j : ℕ) :
      j ∈ offsetHits A H s ↔ j ≤ s ∧ H+j ∈ A ∧ s-j ∈ A := by
    simp only [offsetHits, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨A, hp, hr⟩
    have hsub : offsetHits A H s ⊆ eligibleOffsets F s := by
      intro j hj
      obtain ⟨hjle, _, hjF⟩ := (hits_mem A j).mp hj
      exact (mem_eligible F s j).mpr ⟨hjle, (mem_old_iff (i := s-j) hp (by omega)).mp hjF⟩
    have eq := sumRep_dyadic_offset A H s hs
    rw [hp] at eq
    refine ⟨_, ?_, hr.symm.trans eq⟩
    rw [← eligible_card F s]
    exact Finset.card_le_card hsub
  · rintro ⟨k, hk, hr⟩
    rw [← eligible_card F s] at hk
    obtain ⟨J, hJ, hcard⟩ := Finset.exists_subset_card_eq hk
    let A : Set ℕ := F ∪ {x | ∃ j ∈ J, x = H + j}
    have hp : A ∩ Set.Iio H = F := by
      ext x
      change ((x ∈ F ∨ ∃ j ∈ J, x = H+j) ∧ x < H) ↔ x ∈ F
      constructor
      · rintro ⟨hx, hxH⟩
        rcases hx with hx | ⟨j, _, he⟩
        · exact hx
        · omega
      · intro hx
        exact ⟨Or.inl hx, hF hx⟩
    have hnew (j : ℕ) : H+j ∈ A ↔ j ∈ J := by
      change (H+j ∈ F ∨ ∃ q ∈ J, H+j = H+q) ↔ j ∈ J
      constructor
      · rintro (hf | ⟨q, hq, he⟩)
        · have hbad : H+j < H := hF hf
          omega
        · exact (Nat.add_left_cancel he).symm ▸ hq
      · intro hj
        exact Or.inr ⟨j,hj,rfl⟩
    have hh : offsetHits A H s = J := by
      ext j
      rw [hits_mem, hnew]
      constructor
      · exact fun hj => hj.2.1
      · intro hj
        have he := (mem_eligible F s j).mp (hJ hj)
        exact ⟨he.1, hj, (mem_old_iff (i := s-j) hp (by omega)).mpr he.2⟩
    refine ⟨A,hp,?_⟩
    rw [sumRep_dyadic_offset A H s hs, hp, hh, hcard]
    exact hr.symm

end Erdos66Certificates

#print axioms Erdos66Certificates.single_row_extension_iff
