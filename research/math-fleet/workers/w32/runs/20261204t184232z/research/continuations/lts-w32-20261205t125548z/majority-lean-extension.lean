
namespace Fleet661

/-- Any two strict-majority tags from the same prime alphabet intersect. -/
theorem majority_tag_intersects
    {α : Type*} [DecidableEq α] (S A B : Finset α)
    (hA : A ⊆ S) (hB : B ⊆ S) (h : S.card < A.card + B.card) :
    ∃ i, i ∈ A ∧ i ∈ B := by
  by_contra hn
  have hd : Disjoint A B := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact hn ⟨a, ha, hb⟩)
  have hc := Finset.card_le_card (Finset.union_subset hA hB)
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

/-- In the injective packing regime the complete vector palette contains
one different vector for each ordered pair. -/
theorem crossSub_card_eq_mul_of_no_nonzero_common_delta
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B,
      a - a' = b - b' → a = a') :
    ((A ×ˢ B).image (fun z : G × G => z.1-z.2)).card = A.card*B.card := by
  rw [Finset.card_image_of_injOn (crossSub_injOn_of_no_nonzero_common_delta A B h),
    Finset.card_product]

/-- The algebraic step from a representation cap and a scalar second moment
to an actual palette lower bound. The analytic second moment is separate. -/
theorem palette_second_moment_algebra
    (P R S k M : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hpair : P ≤ R*S) (hCS : S^2 ≤ k*M) :
    P^2 ≤ R^2*k*M := by
  have hRS : 0 ≤ R*S := mul_nonneg hR hS
  have hsq : P^2 ≤ (R*S)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpair) (add_nonneg hRS hP)]
  calc
    P^2 ≤ (R*S)^2 := hsq
    _ = R^2*S^2 := by ring
    _ ≤ R^2*(k*M) := mul_le_mul_of_nonneg_left hCS (sq_nonneg R)
    _ = R^2*k*M := by ring

end Fleet661
