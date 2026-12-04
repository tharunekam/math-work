import W34Signed

namespace W34Difference

open W34Signed

def differenceSet (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))

def translateSet (S : Finset ℤ) (d : ℤ) : Finset ℤ :=
  S.image (fun x => x + d)

def leftStar (A : Finset ℕ) (a : ℕ) : Finset ℤ :=
  A.image (fun v : ℕ => (a : ℤ) - (v : ℤ))

def rightStar (A : Finset ℕ) (b : ℕ) : Finset ℤ :=
  A.image (fun u : ℕ => (u : ℤ) - (b : ℤ))

theorem mem_differenceSet {A : Finset ℕ} {x : ℤ} :
    x ∈ differenceSet A ↔
      ∃ u ∈ A, ∃ v ∈ A, (u : ℤ) - (v : ℤ) = x := by
  unfold differenceSet
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨⟨u, v⟩, huv, hval⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    exact ⟨u, hu, v, hv, hval⟩
  · rintro ⟨u, hu, v, hv, hval⟩
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, hval⟩

/-- Padding by a gives the two-term uniqueness consequence of B3. -/
theorem pair_sum_unique
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b u v : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hsum : a + b = u + v) :
    (a ::ₘ b ::ₘ (0 : Multiset ℕ)) =
      (u ::ₘ v ::ₘ (0 : Multiset ℕ)) := by
  have htrip :
      (a ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℕ)) =
        (a ::ₘ u ::ₘ v ::ₘ (0 : Multiset ℕ)) := by
    apply hB3
    · simp
    · simp
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simpa [add_assoc] using congrArg (fun n : ℕ => a + n) hsum
  exact (Multiset.cons_inj_right a).mp htrip

/-- The intersection of the difference set with a translate by a nonzero
difference of two elements consists exactly of the two associated stars. -/
theorem difference_inter_translate
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    differenceSet A ∩
        translateSet (differenceSet A) ((a : ℤ) - (b : ℤ)) =
      leftStar A a ∪ rightStar A b := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxD, hxT⟩
    rcases mem_differenceSet.mp hxD with ⟨u, hu, v, hv, huv⟩
    rcases Finset.mem_image.mp hxT with ⟨y, hyD, hyx⟩
    rcases mem_differenceSet.mp hyD with ⟨w, hw, z, hz, hwz⟩
    have hsum : u + b + z = w + a + v := by omega
    have htrip :
        (u ::ₘ b ::ₘ z ::ₘ (0 : Multiset ℕ)) =
          (a ::ₘ w ::ₘ v ::ₘ (0 : Multiset ℕ)) := by
      apply hB3
      · simp
      · simp
      · intro n hn
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hn
        rcases hn with rfl | rfl | rfl <;> assumption
      · intro n hn
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hn
        rcases hn with rfl | rfl | rfl <;> assumption
      · simpa [add_assoc, add_comm, add_left_comm] using hsum
    have hamem : a ∈ u ::ₘ b ::ₘ z ::ₘ (0 : Multiset ℕ) := by
      rw [htrip]
      simp
    have hauz : a = u ∨ a = z := by
      simpa [hne] using hamem
    apply Finset.mem_union.mpr
    rcases hauz with hau | haz
    · left
      apply Finset.mem_image.mpr
      refine ⟨v, hv, ?_⟩
      rw [hau]
      exact huv
    · right
      apply Finset.mem_image.mpr
      refine ⟨w, hw, ?_⟩
      omega
  · intro hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · rcases Finset.mem_image.mp hxL with ⟨v, hv, hav⟩
      apply Finset.mem_inter.mpr
      constructor
      · exact mem_differenceSet.mpr ⟨a, ha, v, hv, hav⟩
      · apply Finset.mem_image.mpr
        refine ⟨(b : ℤ) - (v : ℤ), ?_, ?_⟩
        · exact mem_differenceSet.mpr ⟨b, hb, v, hv, rfl⟩
        · omega
    · rcases Finset.mem_image.mp hxR with ⟨u, hu, hub⟩
      apply Finset.mem_inter.mpr
      constructor
      · exact mem_differenceSet.mpr ⟨u, hu, b, hb, hub⟩
      · apply Finset.mem_image.mpr
        refine ⟨(u : ℤ) - (a : ℤ), ?_, ?_⟩
        · exact mem_differenceSet.mpr ⟨u, hu, a, ha, rfl⟩
        · omega

/-- This overlap identity also holds when a = b, when the displayed
two-element finset reduces to a singleton. -/
theorem star_inter
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    leftStar A a ∩ rightStar A b = {0, (a : ℤ) - (b : ℤ)} := by
  ext x
  simp only [Finset.mem_inter, leftStar, rightStar, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨v, hv, hav⟩, ⟨u, hu, hub⟩⟩
    have hsum : a + b = u + v := by omega
    have hpair := pair_sum_unique hB3 ha hb hu hv hsum
    rcases pair_eq_cases hpair with ⟨hau, hbv⟩ | ⟨hav', hbu⟩
    · right
      omega
    · left
      omega
  · rintro (rfl | rfl)
    · exact ⟨⟨a, ha, by simp⟩, ⟨b, hb, by simp⟩⟩
    · exact ⟨⟨b, hb, rfl⟩, ⟨a, ha, rfl⟩⟩

theorem card_leftStar (A : Finset ℕ) (a : ℕ) :
    (leftStar A a).card = A.card := by
  unfold leftStar
  apply Finset.card_image_of_injective
  intro u v h
  change (a : ℤ) - (u : ℤ) = (a : ℤ) - (v : ℤ) at h
  omega

theorem card_rightStar (A : Finset ℕ) (b : ℕ) :
    (rightStar A b).card = A.card := by
  unfold rightStar
  apply Finset.card_image_of_injective
  intro u v h
  change (u : ℤ) - (b : ℤ) = (v : ℤ) - (b : ℤ) at h
  omega

theorem card_star_union
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (leftStar A a ∪ rightStar A b).card = 2 * A.card - 2 := by
  have hdelta : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
  have hinter :
      (leftStar A a ∩ rightStar A b).card = 2 := by
    rw [star_inter hB3 ha hb]
    simp [Ne.symm hdelta]
  have hcard := Finset.card_union_add_card_inter (leftStar A a) (rightStar A b)
  rw [hinter, card_leftStar, card_rightStar] at hcard
  omega

theorem card_difference_inter_translate
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (differenceSet A ∩
      translateSet (differenceSet A) ((a : ℤ) - (b : ℤ))).card =
        2 * A.card - 2 := by
  rw [difference_inter_translate hB3 ha hb hne]
  exact card_star_union hB3 ha hb hne

end W34Difference
