import W34Difference

/-! # Neighbors of a point outside a translated or reflected B₃ set -/

namespace W872OutsideNeighbors

open W34Signed W34Difference

def neighbors (A : Finset ℕ) (L : Finset ℤ) (x : ℤ) : Finset ℤ :=
  L.filter (fun y => x - y ∈ differenceSet A)

def possibleLabels (A : Finset ℕ) (z : ℤ) : Finset ℕ :=
  A.filter (fun a => z - (a : ℤ) ∈ differenceSet A)

/-- Outside A, every possible label is one of the two positive entries
of the unique unordered signed representation of z. -/
theorem possibleLabels_card_le_two {A : Finset ℕ} (hA : IsB3 A) {z : ℤ}
    (hout : ∀ a ∈ A, z ≠ (a : ℤ)) : (possibleLabels A z).card ≤ 2 := by
  classical
  by_cases h : (possibleLabels A z).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨haA, had⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hb, c, hc, he⟩ := mem_differenceSet.mp had
    have habc : (a : ℤ) + b - c = z := by omega
    have hsub : possibleLabels A z ⊆ ({a, b} : Finset ℕ) := by
      intro d hd
      obtain ⟨hdA, hdd⟩ := Finset.mem_filter.mp hd
      obtain ⟨e, heA, f, hfA, heq⟩ := mem_differenceSet.mp hdd
      have hdef : (d : ℤ) + e - f = z := by omega
      obtain ⟨_, hp⟩ := signedTriple_unique_of_outside hA
        haA hb hc hdA heA hfA hout habc hdef
      rcases pair_eq_cases hp with h | h
      · simp [← h.1]
      · simp [← h.2]
    apply (Finset.card_le_card hsub).trans
    by_cases hab : a = b <;> simp [hab]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem translate_neighbors_le_two {A : Finset ℕ} (hA : IsB3 A) {t x : ℤ}
    (hout : x ∉ A.image (fun a => t + (a : ℤ))) :
    (neighbors A (A.image (fun a => t + (a : ℤ))) x).card ≤ 2 := by
  classical
  have hout' : ∀ a ∈ A, x - t ≠ (a : ℤ) := by
    intro a ha he
    exact hout (Finset.mem_image.mpr ⟨a, ha, by dsimp; omega⟩)
  have hsub : neighbors A (A.image (fun a => t + (a : ℤ))) x ⊆
      (possibleLabels A (x - t)).image (fun a => t + (a : ℤ)) := by
    intro y hy
    obtain ⟨hyL, hyD⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp hyL
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, hay⟩
    have he : (x - t) - (a : ℤ) = x - y := by dsimp at hay; omega
    exact he.symm ▸ hyD
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (possibleLabels_card_le_two hA hout'))

theorem reflected_neighbors_le_two {A : Finset ℕ} (hA : IsB3 A) {t x : ℤ}
    (hout : x ∉ A.image (fun a => t - (a : ℤ))) :
    (neighbors A (A.image (fun a => t - (a : ℤ))) x).card ≤ 2 := by
  classical
  have hout' : ∀ a ∈ A, t - x ≠ (a : ℤ) := by
    intro a ha he
    exact hout (Finset.mem_image.mpr ⟨a, ha, by dsimp; omega⟩)
  have hsub : neighbors A (A.image (fun a => t - (a : ℤ))) x ⊆
      (possibleLabels A (t - x)).image (fun a => t - (a : ℤ)) := by
    intro y hy
    obtain ⟨hyL, hyD⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp hyL
    obtain ⟨b, hb, c, hc, hbc⟩ := mem_differenceSet.mp hyD
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, hay⟩
    exact mem_differenceSet.mpr ⟨c, hc, b, hb, by dsimp at hay; omega⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (possibleLabels_card_le_two hA hout'))

end W872OutsideNeighbors
