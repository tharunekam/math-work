
namespace Fleet661

/-- The shell description tests all mixed pairs, not just a set of candidate
norms of isolated points. -/
theorem integerCrossPalette_subset_iff_difference_shell
    (A B : Finset (ℤ × ℤ)) (S : Finset ℤ) :
    integerCrossPalette A B ⊆ S ↔
      ∀ a ∈ A, ∀ b ∈ B,
        integerSquaredDelta (a.1-b.1, a.2-b.2) (0,0) ∈ S := by
  constructor
  · intro h a ha b hb
    have hm : integerSquaredDelta a b ∈ integerCrossPalette A B :=
      Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
    simpa [integerSquaredDelta] using h hm
  · intro h t ht
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    simpa [integerSquaredDelta] using h a ha b hb

/-- Pinning one point constrains all opposite points to one translated shell. -/
theorem integer_anchored_opposite_shell
    (A B : Finset (ℤ × ℤ)) (S : Finset ℤ) (c : ℤ × ℤ)
    (hc : c ∈ A) (h : integerCrossPalette A B ⊆ S) :
    ∀ b ∈ B, integerSquaredDelta (b.1-c.1, b.2-c.2) (0,0) ∈ S := by
  intro b hb
  have heq : integerSquaredDelta (b.1-c.1, b.2-c.2) (0,0) =
      integerSquaredDelta (c.1-b.1, c.2-b.2) (0,0) := by
    simp only [integerSquaredDelta]
    ring
  rw [heq]
  exact (integerCrossPalette_subset_iff_difference_shell A B S).mp h c hc b hb

/-- Translation preserves the full integer palette. -/
theorem integerCrossPalette_translate_sub
    (A B : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    integerCrossPalette (A.image fun a => (a.1-c.1,a.2-c.2))
      (B.image fun b => (b.1-c.1,b.2-c.2)) = integerCrossPalette A B := by
  have heq (a b : ℤ × ℤ) :
      integerSquaredDelta (a.1-c.1,a.2-c.2) (b.1-c.1,b.2-c.2) =
        integerSquaredDelta a b := by
    simp only [integerSquaredDelta]
    ring
  ext t
  constructor
  · intro ht
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [heq]
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
  · intro ht
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image.mpr ⟨((a.1-c.1,a.2-c.2),(b.1-c.1,b.2-c.2)),
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,
        Finset.mem_image_of_mem _ hb⟩, heq a b⟩

/-- A primitive five-value extension of the six-point four-value seed. -/
def anchoredSixA : Finset (ℤ × ℤ) :=
  {(0,0), (-13,-9), (-11,-11), (-11,-9), (-11,-7), (-9,-9)}

def anchoredSixB : Finset (ℤ × ℤ) :=
  {(-21,-8), (-12,-19), (-12,1), (-10,1), (-1,-10), (-1,-8)}

theorem anchoredSix_certificate :
    anchoredSixA.card = 6 ∧ anchoredSixB.card = 6 ∧
    Disjoint anchoredSixA anchoredSixB ∧
    integerCrossPalette anchoredSixA anchoredSixB = {65,101,109,145,505} := by
  decide

theorem anchoredSix_actual_count :
    (Erdos661.crossDistanceSet (anchoredSixA.image integerPlanePoint)
      (anchoredSixB.image integerPlanePoint)).card = 5 := by
  rw [integer_crossDistanceSet_card, anchoredSix_certificate.2.2.2]
  decide

end Fleet661
