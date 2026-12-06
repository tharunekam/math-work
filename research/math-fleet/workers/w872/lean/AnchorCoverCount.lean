import StabilityGeometry

namespace W872AnchorCoverCount

open W34Signed W34Difference W872StabilityGeometry

/-- Difference-set membership has the same orientation as its reverse. -/
theorem difference_mem_swap {A : Finset ℕ} {x y : ℤ} :
    x - y ∈ differenceSet A ↔ y - x ∈ differenceSet A := by
  constructor <;> intro h <;>
    obtain ⟨a, ha, b, hb, he⟩ := mem_differenceSet.mp h <;>
    exact mem_differenceSet.mpr ⟨b, hb, a, ha, by omega⟩

/-- The two anchor-containing copies cover the common neighbors, and the
two distinct anchors themselves are counted in both copies. -/
theorem anchor_cover_count {A : Finset ℕ} {B : Finset ℤ} (hA : IsB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (t : ℤ)
    (hu : t + (a : ℤ) ∈ B) (hv : t + (b : ℤ) ∈ B) :
    (B.filter (fun z => (t + (a : ℤ)) - z ∈ differenceSet A ∧
      (t + (b : ℤ)) - z ∈ differenceSet A)).card + 2 ≤
        (B ∩ A.image (fun v => t + (v : ℤ))).card +
        (B ∩ A.image (fun v => t + (a : ℤ) + (b : ℤ) - (v : ℤ))).card := by
  classical
  let u : ℤ := t + a
  let v : ℤ := t + b
  let L := B ∩ A.image (fun c => t + (c : ℤ))
  let R := B ∩ A.image (fun c => t + (a : ℤ) + (b : ℤ) - (c : ℤ))
  let K := B.filter (fun z => u - z ∈ differenceSet A ∧ v - z ∈ differenceSet A)
  have huv : u ≠ v := by dsimp [u, v]; omega
  have huL : u ∈ L := Finset.mem_inter.mpr ⟨hu, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  have hvL : v ∈ L := Finset.mem_inter.mpr ⟨hv, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  have huR : u ∈ R := Finset.mem_inter.mpr
    ⟨hu, Finset.mem_image.mpr ⟨b, hb, by dsimp [u]; omega⟩⟩
  have hvR : v ∈ R := Finset.mem_inter.mpr
    ⟨hv, Finset.mem_image.mpr ⟨a, ha, by dsimp [v]; omega⟩⟩
  have htwo : ({u, v} : Finset ℤ) ⊆ L ∩ R := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨huL, huR⟩
    · exact Finset.mem_inter.mpr ⟨hvL, hvR⟩
  have hcardTwo : 2 ≤ (L ∩ R).card := by simpa [huv] using Finset.card_le_card htwo
  have hcover : K ⊆ L ∪ R := by
    intro z hz
    obtain ⟨hzB, huz, hvz⟩ := Finset.mem_filter.mp hz
    have h := anchor_cover hA ha hb hab t z
      ((difference_mem_swap (A := A)).mp huz) ((difference_mem_swap (A := A)).mp hvz)
    rcases Finset.mem_union.mp h with hL | hR
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hzB, hL⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hzB, hR⟩))
  have hc := Finset.card_le_card hcover
  have hbalance := Finset.card_union_add_card_inter L R
  change K.card + 2 ≤ L.card + R.card
  omega

end W872AnchorCoverCount
