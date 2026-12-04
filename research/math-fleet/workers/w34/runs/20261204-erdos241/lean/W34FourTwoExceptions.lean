import W34FourTwoInterval
import W34DoubleSigned

/-! # Three representative equality events in an ordered four-plus-two fiber -/

open scoped BigOperators

namespace W34FourTwoExceptions

open W34Signed W34Energy W34R4Interval W34FourTwoInterval W34TripleOrderings

/-- Summing four-sum fibers along the doubled-label residual costs at most four
times the square of the number of labels, including a possible zero residual. -/
theorem sum_r4_doubled_label_le {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    (∑ a ∈ A, r4 A (t - (a : ℤ) - a)) ≤ 4 * A.card ^ 2 := by
  classical
  by_cases hzero : ∃ a ∈ A, t - (a : ℤ) - a = 0
  · obtain ⟨a₀, ha₀, ht⟩ := hzero
    have hother (a : ℕ) (ha : a ∈ A.erase a₀) :
        r4 A (t - (a : ℤ) - a) ≤ 2 * A.card := by
      apply W34R4Sharp.r4_le_twice_card hB3
      intro hD
      rcases W34Difference.mem_differenceSet.mp hD with ⟨u, hu, v, hv, heq⟩
      have hval : 2 * (a₀ : ℤ) - u = 2 * (a : ℤ) - v := by omega
      have h := W34DoubleSigned.doubleSigned_unique hB3 ha₀ hu
        (Finset.mem_of_mem_erase ha) hv hval
      exact (Finset.mem_erase.mp ha).1 h.1.symm
    have hrest : (∑ a ∈ A.erase a₀, r4 A (t - (a : ℤ) - a)) ≤ 2 * A.card ^ 2 := by
      calc
        _ ≤ ∑ _a ∈ A.erase a₀, 2 * A.card := Finset.sum_le_sum hother
        _ = (A.erase a₀).card * (2 * A.card) :=
          Finset.sum_const_nat (fun _ _ => rfl)
        _ ≤ A.card * (2 * A.card) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
        _ = _ := by ring
    have hat : r4 A (t - (a₀ : ℤ) - a₀) ≤ 2 * A.card ^ 2 := by
      rw [ht, W34R4Difference.r4_zero hB3]
      omega
    have he := Finset.sum_erase_add A (fun a : ℕ => r4 A (t - (a : ℤ) - a)) ha₀
    omega
  · calc
      _ ≤ ∑ _a ∈ A, 4 * A.card := by
        apply Finset.sum_le_sum
        intro a ha
        exact W34ResidualInterval.r4_nonzero_le_four_card hB3 (fun h => hzero ⟨a, ha, h⟩)
      _ = A.card * (4 * A.card) := Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := by ring

/-- A prescribed equality between the first two positive entries. -/
theorem card_first_pos_repeat_le {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    ((fourTwoFiber A t).filter (fun p => p.1.1 = p.1.2)).card ≤ 4 * A.card ^ 2 := by
  classical
  let B (a : ℕ) : Finset Six := (quadFiber A (t - (a : ℤ) - a)).image
    (fun q : Quad => (⟨(a, a), q⟩ : Six))
  have hsub : (fourTwoFiber A t).filter (fun p => p.1.1 = p.1.2) ⊆ A.biUnion B := by
    rintro ⟨⟨a, b⟩, q⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hf, heq⟩
    change a = b at heq
    subst b
    change (⟨(a, a), q⟩ : Six) ∈
      (A ×ˢ A).sigma (fun p : ℕ × ℕ => quadFiber A (residual t p)) at hf
    rcases Finset.mem_sigma.mp hf with ⟨hab, hq⟩
    obtain ⟨ha, _⟩ := Finset.mem_product.mp hab
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, (B a).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, r4 A (t - (a : ℤ) - a) := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.card_image_le
    _ ≤ _ := sum_r4_doubled_label_le hB3 t

private theorem card_triple_cover_le {A : Finset ℕ} (hB3 : IsB3 A) (S : Finset Six)
    (u : ℕ × ℕ → ℤ) (f : ℕ × ℕ → OrderedTriple → Six)
    (hsub : S ⊆ (A ×ˢ A).biUnion
      (fun p => (sumTripleFiber A (u p)).image (f p))) :
    S.card ≤ 6 * A.card ^ 2 := by
  classical
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ A ×ˢ A, ((sumTripleFiber A (u p)).image (f p)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ A ×ˢ A, 6 := by
      apply Finset.sum_le_sum
      intro p _
      exact Finset.card_image_le.trans (card_sumTripleFiber_le_six hB3 _)
    _ = (A ×ˢ A).card * 6 := Finset.sum_const_nat (fun _ _ => rfl)
    _ = _ := by rw [Finset.card_product]; ring

/-- A prescribed equality between the two negative entries. -/
theorem card_neg_repeat_le {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    ((fourTwoFiber A t).filter (fun p => p.2.2.1 = p.2.2.2)).card ≤ 6 * A.card ^ 2 := by
  classical
  apply card_triple_cover_le hB3 _ (fun p => t + 2 * (p.1 : ℤ) - p.2)
    (fun p z => ⟨z.1, ((z.2, p.2), (p.1, p.1))⟩)
  rintro ⟨⟨a, b⟩, ⟨⟨c, d⟩, ⟨u, v⟩⟩⟩ hp
  rcases Finset.mem_filter.mp hp with ⟨hf, heq⟩
  change u = v at heq
  subst v
  rcases mem_fourTwoFiber.mp hf with ⟨ha, hb, hc, hd, hu, _, hv⟩
  dsimp only at hv
  apply Finset.mem_biUnion.mpr
  refine ⟨(u, d), Finset.mem_product.mpr ⟨hu, hd⟩, Finset.mem_image.mpr ?_⟩
  refine ⟨((a, b), c), mem_sumTripleFiber.mpr ⟨ha, hb, hc, ?_⟩, rfl⟩
  dsimp only
  omega

/-- A prescribed equality between the first positive and first negative entries. -/
theorem card_first_cross_le {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    ((fourTwoFiber A t).filter (fun p => p.1.1 = p.2.2.1)).card ≤ 6 * A.card ^ 2 := by
  classical
  apply card_triple_cover_le hB3 _ (fun p => t + (p.2 : ℤ))
    (fun p z => ⟨(p.1, z.1.1), ((z.1.2, z.2), (p.1, p.2))⟩)
  rintro ⟨⟨a, b⟩, ⟨⟨c, d⟩, ⟨u, v⟩⟩⟩ hp
  rcases Finset.mem_filter.mp hp with ⟨hf, heq⟩
  change a = u at heq
  subst u
  rcases mem_fourTwoFiber.mp hf with ⟨ha, hb, hc, hd, _, hv, hval⟩
  dsimp only at hval
  apply Finset.mem_biUnion.mpr
  refine ⟨(a, v), Finset.mem_product.mpr ⟨ha, hv⟩, Finset.mem_image.mpr ?_⟩
  refine ⟨((b, c), d), mem_sumTripleFiber.mpr ⟨hb, hc, hd, ?_⟩, rfl⟩
  dsimp only
  omega

end W34FourTwoExceptions
