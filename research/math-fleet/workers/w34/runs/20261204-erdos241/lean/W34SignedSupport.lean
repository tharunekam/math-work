import W34SignedCount

namespace W34SignedSupport

open W34Signed

def fullSignedImage (A : Finset ℕ) : Finset ℤ :=
  ((A ×ˢ A) ×ˢ A).image
    (fun p : (ℕ × ℕ) × ℕ =>
      (p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2 : ℤ))

def castSet (A : Finset ℕ) : Finset ℤ :=
  A.image (fun a : ℕ => (a : ℤ))

/-- Remove the two possible cancellations from a signed triple.
The positive pair is then sorted, with repetitions still allowed. -/
theorem fullSignedImage_eq (A : Finset ℕ) :
    fullSignedImage A = signedImage A ∪ castSet A := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨⟨⟨a, b⟩, c⟩, habc, hval⟩
    change (a : ℤ) + (b : ℤ) - (c : ℤ) = x at hval
    rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    by_cases hca : c = a
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨b, hb, by omega⟩
    · by_cases hcb : c = b
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        exact ⟨a, ha, by omega⟩
      · apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        rcases le_total a b with hab | hba
        · refine ⟨⟨c, (a, b)⟩, ?_, ?_⟩
          · exact mem_signedDomain.mpr ⟨ha, hb, hc, hab, hca, hcb⟩
          · exact hval
        · refine ⟨⟨c, (b, a)⟩, ?_, ?_⟩
          · exact mem_signedDomain.mpr ⟨hb, ha, hc, hba, hcb, hca⟩
          · dsimp [signedValue]
            omega
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨⟨c, a, b⟩, ht, hval⟩
      rcases mem_signedDomain.mp ht with ⟨ha, hb, hc, _, _, _⟩
      apply Finset.mem_image.mpr
      refine ⟨((a, b), c), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hc⟩
      · exact hval
    · rcases Finset.mem_image.mp hx with ⟨a, ha, hval⟩
      change (a : ℤ) = x at hval
      apply Finset.mem_image.mpr
      refine ⟨((a, a), a), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, ha⟩
      · change (a : ℤ) + (a : ℤ) - (a : ℤ) = x
        omega

theorem card_castSet (A : Finset ℕ) :
    (castSet A).card = A.card := by
  unfold castSet
  apply Finset.card_image_of_injective
  intro a b hab
  change (a : ℤ) = (b : ℤ) at hab
  omega

/-- Exact classical cardinality of A+A-A for a B3 set. -/
theorem card_fullSignedImage
    {A : Finset ℕ} (hB3 : IsB3 A) :
    (fullSignedImage A).card =
      A.card ^ 2 * (A.card - 1) / 2 + A.card := by
  rw [fullSignedImage_eq]
  have hd : Disjoint (signedImage A) (castSet A) := signedImage_disjoint_cast hB3
  rw [Finset.card_union_of_disjoint hd]
  rw [card_signedImage hB3, card_castSet]

theorem fullSignedImage_subset_interval
    {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    fullSignedImage A ⊆ Finset.Icc ((2 : ℤ) - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨⟨a, b⟩, c⟩, habc, hval⟩
  change (a : ℤ) + (b : ℤ) - (c : ℤ) = x at hval
  rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  have haI := Finset.mem_Icc.mp (hA ha)
  change 1 ≤ a ∧ a ≤ N at haI
  have hbI := Finset.mem_Icc.mp (hA hb)
  change 1 ≤ b ∧ b ≤ N at hbI
  have hcI := Finset.mem_Icc.mp (hA hc)
  change 1 ≤ c ∧ c ≤ N at hcI
  apply Finset.mem_Icc.mpr
  constructor <;> omega

/-- The elementary interval support bound, including N=0.
Its leading coefficient is 6, so it does not settle Erdos241. -/
theorem elementary_card_bound
    {A : Finset ℕ} {N : ℕ}
    (hB3 : IsB3 A) (hA : A ⊆ Finset.Icc 1 N) :
    A.card ^ 2 * (A.card - 1) / 2 + A.card ≤ 3 * N - 2 := by
  have hcard := Finset.card_le_card (fullSignedImage_subset_interval hA)
  rw [card_fullSignedImage hB3, Int.card_Icc] at hcard
  have hinterval :
      (2 * (N : ℤ) - 1 + 1 - (2 - (N : ℤ))).toNat = 3 * N - 2 := by
    omega
  simpa only [hinterval] using hcard

end W34SignedSupport
