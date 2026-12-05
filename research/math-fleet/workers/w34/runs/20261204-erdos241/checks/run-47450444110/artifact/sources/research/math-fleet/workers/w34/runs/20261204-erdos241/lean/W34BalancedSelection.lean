import W34DensestSubset
import W34EndpointRow

/-! # Deletion degrees and endpoints of a maximizing proper-block subset -/

open scoped BigOperators
open W34PackingFamily W34EndpointRow W34PackingVectors W34DensestSubset

namespace W34BalancedSelection

def weight (t : ℤ) (A : Finset ℕ) : ℕ := (properBlocks A t).card

theorem erase_blocks (A : Finset ℕ) (t : ℤ) (i : ℕ) :
    properBlocks (A.erase i) t =
      (properBlocks A t).filter (fun B => i ∉ B.1 ∪ B.2) := by
  ext B
  constructor
  · intro h
    obtain ⟨hp,hq,hcp,hcq,hd,hs⟩ := mem_properBlocks.mp h
    apply Finset.mem_filter.mpr
    refine ⟨mem_properBlocks.mpr
      ⟨hp.trans (Finset.erase_subset _ _),hq.trans (Finset.erase_subset _ _),hcp,hcq,hd,hs⟩,?_⟩
    intro hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (Finset.mem_erase.mp (hp hi)).1 rfl
    · exact (Finset.mem_erase.mp (hq hi)).1 rfl
  · intro h
    obtain ⟨hB,hnot⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hq,hcp,hcq,hd,hs⟩ := mem_properBlocks.mp hB
    apply mem_properBlocks.mpr
    refine ⟨?_,?_,hcp,hcq,hd,hs⟩
    · intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_,hp hx⟩
      intro he
      subst x
      exact hnot (Finset.mem_union_left _ hx)
    · intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_,hq hx⟩
      intro he
      subst x
      exact hnot (Finset.mem_union_right _ hx)

theorem degree_eq_deletion (A : Finset ℕ) (t : ℤ) (i : ℕ) :
    weight t A - weight t (A.erase i) = (incident (properBlocks A t) i).card := by
  have h := Finset.card_filter_add_card_filter_not (s:=properBlocks A t)
    (fun B => i ∈ B.1 ∪ B.2)
  rw [← erase_blocks] at h
  unfold weight incident
  omega

theorem densest_degree {A B : Finset ℕ} (t : ℤ) (hBA : B ⊆ A)
    (hmax : ∀ C ⊆ A, C.Nonempty → density (weight t) C ≤ density (weight t) B)
    {i : ℕ} (hi : i ∈ B) (hk : 2 ≤ B.card) :
    density (weight t) B * ((B.card:ℝ)^3-((B.card:ℝ)-1)^3) ≤
      ((incident (properBlocks B t) i).card:ℝ) := by
  have hmono : weight t (B.erase i) ≤ weight t B :=
    Finset.card_le_card (properBlocks_mono (Finset.erase_subset _ _) t)
  have h := densest_erase_degree hBA hmax hi hk hmono
  rwa [degree_eq_deletion] at h

theorem card_ge_six_of_block {A : Finset ℕ} {t : ℤ} (h : 0 < weight t A) : 6 ≤ A.card := by
  obtain ⟨B,hB⟩ := Finset.card_pos.mp h
  obtain ⟨hP,hQ,hp,hq,hd,_⟩ := mem_properBlocks.mp hB
  have hcard := Finset.card_le_card (Finset.union_subset hP hQ)
  rw [Finset.card_union_of_disjoint hd,hp,hq] at hcard
  exact hcard

theorem far_endpoint {A : Finset ℕ} (hk : 2 ≤ A.card) :
    ∃ v ∈ A, 0 < |centeredLabel A v| ∧
      ∀ i ∈ A, meanLabel A - |centeredLabel A v| ≤ (i:ℝ) ∧
        (i:ℝ) ≤ meanLabel A + |centeredLabel A v| := by
  have ha : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image A (fun i => |centeredLabel A i|) ha
  have hR : 0 < |centeredLabel A v| := by
    by_contra! hn
    have hzero : ∀ i ∈ A, centeredLabel A i=0 := by
      intro i hi
      exact abs_eq_zero.mp (le_antisymm ((hmax i hi).trans hn) (abs_nonneg _))
    have hz : (∑ i ∈ A, centeredLabel A i^2)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero i hi]
      norm_num
    exact (ne_of_gt (centeredLabel_sum_sq_pos hk)) hz
  refine ⟨v,hv,hR,?_⟩
  intro i hi
  obtain ⟨hl,hu⟩ := abs_le.mp (hmax i hi)
  change -|centeredLabel A v| ≤ (i:ℝ)-meanLabel A at hl
  change (i:ℝ)-meanLabel A ≤ |centeredLabel A v| at hu
  constructor <;> linarith

end W34BalancedSelection
