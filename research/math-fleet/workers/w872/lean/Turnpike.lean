import W34Difference

namespace W872Turnpike

open W34Signed W34Difference

private theorem nonzero_difference_unique {A : Finset ℕ} (hA : IsB3 A)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (he : (a : ℤ) - b = (c : ℤ) - d) : a = c ∧ b = d := by
  have hs : a + d = c + b := by omega
  rcases pair_eq_cases (pair_sum_unique hA ha hd hc hb hs) with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact (hab h.1).elim

/-- Two nonzero difference labels at distance in the difference set
share their first or second coordinate. Equal labels are allowed. -/
theorem share_coordinate {A : Finset ℕ} (hA : IsB3 A)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hcd : c ≠ d)
    (h : ((a : ℤ) - b) - ((c : ℤ) - d) ∈ differenceSet A) : a = c ∨ b = d := by
  have hu : (a : ℤ) - b ∈ leftStar A c ∪ rightStar A d := by
    rw [← difference_inter_translate hA hc hd hcd]
    apply Finset.mem_inter.mpr
    refine ⟨mem_differenceSet.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨_, h, by dsimp; omega⟩
  rcases Finset.mem_union.mp hu with hr | ht
  · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hr
    exact Or.inl (nonzero_difference_unique hA ha hb hc hv hab he.symm).1
  · obtain ⟨u, hus, he⟩ := Finset.mem_image.mp ht
    exact Or.inr (nonzero_difference_unique hA ha hb hus hd hab he.symm).2

private theorem common_coordinate {ι : Type*} (o : ι) (r c : ι → ℕ)
    (h : ∀ i j, r i = r j ∨ c i = c j) :
    (∀ i, r i = r o) ∨ (∀ i, c i = c o) := by
  classical
  by_cases hrow : ∀ i, r i = r o
  · exact Or.inl hrow
  · push_neg at hrow
    obtain ⟨j, hj⟩ := hrow
    have hjc := (h j o).resolve_left hj
    right
    intro i
    rcases h i o with hir | hic
    · have hne : r i ≠ r j := fun he => hj (he.symm.trans hir)
      exact ((h i j).resolve_left hne).trans hjc
    · exact hic

/-- If all differences of a nonempty finite integer set B occur in a B₃ set A,
then a translation of A or its reflection contains B. -/
theorem turnpike_containment {A : Finset ℕ} {B : Finset ℤ} (hA : IsB3 A)
    (hB : B.Nonempty) (hdiff : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ differenceSet A) :
    ∃ t : ℤ, B ⊆ A.image (fun a => t + (a : ℤ)) ∨
      B ⊆ A.image (fun a => t - (a : ℤ)) := by
  classical
  obtain ⟨z, hz⟩ := hB
  let ι := {x : ℤ // x ∈ B ∧ x ≠ z}
  by_cases hex : Nonempty ι
  · obtain ⟨o⟩ := hex
    have hrep (i : ι) : ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = i.val - z := by
      obtain ⟨a, ha, b, hb, he⟩ := mem_differenceSet.mp (hdiff i.val i.property.1 z hz)
      exact ⟨a, b, ha, hb, he⟩
    choose r c hr hc he using hrep
    have hne (i : ι) : r i ≠ c i := by
      intro heq
      have hi := he i
      rw [heq, sub_self] at hi
      exact i.property.2 (by omega)
    have hpair (i j : ι) : r i = r j ∨ c i = c j := by
      apply share_coordinate hA (hr i) (hc i) (hr j) (hc j) (hne i) (hne j)
      have hs : ((r i : ℤ) - c i) - ((r j : ℤ) - c j) = i.val - j.val := by
        rw [he i, he j]
        omega
      rw [hs]
      exact hdiff i.val i.property.1 j.val j.property.1
    rcases common_coordinate o r c hpair with hrow | hcol
    · refine ⟨z + r o, Or.inr ?_⟩
      intro x hx
      by_cases hxz : x = z
      · exact Finset.mem_image.mpr ⟨r o, hr o, by dsimp; omega⟩
      · let i : ι := ⟨x, hx, hxz⟩
        have hi := he i
        rw [hrow i] at hi
        change (r o : ℤ) - c i = x - z at hi
        exact Finset.mem_image.mpr ⟨c i, hc i, by dsimp; omega⟩
    · refine ⟨z - c o, Or.inl ?_⟩
      intro x hx
      by_cases hxz : x = z
      · exact Finset.mem_image.mpr ⟨c o, hc o, by dsimp; omega⟩
      · let i : ι := ⟨x, hx, hxz⟩
        have hi := he i
        rw [hcol i] at hi
        change (r i : ℤ) - c o = x - z at hi
        exact Finset.mem_image.mpr ⟨r i, hr i, by dsimp; omega⟩
  · obtain ⟨a, ha, _, _, _⟩ := mem_differenceSet.mp (hdiff z hz z hz)
    refine ⟨z - a, Or.inl ?_⟩
    intro x hx
    have hxz : x = z := by
      by_contra h
      exact hex ⟨⟨x, hx, h⟩⟩
    exact Finset.mem_image.mpr ⟨a, ha, by dsimp; omega⟩

end W872Turnpike
