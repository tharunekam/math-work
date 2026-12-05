import W34Signed
import W34Difference

namespace W34SignedFiber

open W34Signed

/-- Ordered signed triples, encoded as ((positive, positive), negative). -/
def tripleFiber (A : Finset ℕ) (x : ℤ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((A ×ˢ A) ×ˢ A).filter
    (fun p : (ℕ × ℕ) × ℕ =>
      (p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2 : ℤ) = x)

theorem mem_tripleFiber
    {A : Finset ℕ} {x : ℤ} {p : (ℕ × ℕ) × ℕ} :
    p ∈ tripleFiber A x ↔
      p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A ∧
        (p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2 : ℤ) = x := by
  simp only [tripleFiber, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Any one representation outside A determines every representation,
apart from swapping the two positive entries. -/
theorem tripleFiber_subset_pair
    {A : Finset ℕ} (hB3 : IsB3 A) {x : ℤ}
    (hx : ∀ n ∈ A, x ≠ (n : ℤ))
    {a b c : ℕ} (habc : ((a, b), c) ∈ tripleFiber A x) :
    tripleFiber A x ⊆ {((a, b), c), ((b, a), c)} := by
  intro p hp
  rcases p with ⟨⟨d, e⟩, f⟩
  rcases mem_tripleFiber.mp habc with ⟨ha, hb, hc, hrep⟩
  rcases mem_tripleFiber.mp hp with ⟨hd, he, hf, hrep'⟩
  obtain ⟨hcf, hpair⟩ :=
    signedTriple_unique_of_outside hB3 ha hb hc hd he hf hx hrep hrep'
  rcases pair_eq_cases hpair with ⟨had, hbe⟩ | ⟨hae, hbd⟩
  · have heq : ((d, e), f) = ((a, b), c) := by
      cases hcf
      cases had
      cases hbe
      rfl
    exact Finset.mem_insert.mpr (Or.inl heq)
  · have heq : ((d, e), f) = ((b, a), c) := by
      cases hcf
      cases hae
      cases hbd
      rfl
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq))

theorem card_tripleFiber_le_two
    {A : Finset ℕ} (hB3 : IsB3 A) {x : ℤ}
    (hx : ∀ n ∈ A, x ≠ (n : ℤ)) :
    (tripleFiber A x).card ≤ 2 := by
  by_cases hzero : (tripleFiber A x).card = 0
  · omega
  · obtain ⟨⟨⟨a, b⟩, c⟩, habc⟩ :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    exact (Finset.card_le_card (tripleFiber_subset_pair hB3 hx habc)).trans
      Finset.card_le_two

/-- If t is not a difference of members of A, a-t cannot be a member of A. -/
theorem sub_not_mem_cast_of_not_mem_difference
    {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    ∀ n ∈ A, (a : ℤ) - t ≠ (n : ℤ) := by
  intro n hn heq
  apply ht
  apply W34Difference.mem_differenceSet.mpr
  exact ⟨a, ha, n, hn, by omega⟩

/-- The corresponding plus-shift fact supports the negative-coordinate marginal. -/
theorem add_not_mem_cast_of_not_mem_difference
    {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    ∀ n ∈ A, (a : ℤ) + t ≠ (n : ℤ) := by
  intro n hn heq
  apply ht
  apply W34Difference.mem_differenceSet.mpr
  exact ⟨n, hn, a, ha, by omega⟩

theorem card_tripleFiber_sub_le_two
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a : ℕ} (ha : a ∈ A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    (tripleFiber A ((a : ℤ) - t)).card ≤ 2 :=
  card_tripleFiber_le_two hB3
    (sub_not_mem_cast_of_not_mem_difference ha ht)

theorem card_tripleFiber_add_le_two
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a : ℕ} (ha : a ∈ A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    (tripleFiber A ((a : ℤ) + t)).card ≤ 2 :=
  card_tripleFiber_le_two hB3
    (add_not_mem_cast_of_not_mem_difference ha ht)

end W34SignedFiber
