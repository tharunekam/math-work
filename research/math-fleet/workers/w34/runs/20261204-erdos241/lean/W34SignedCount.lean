import W34Signed

namespace W34Signed

/-- Canonically ordered pairs, including equal entries. -/
def sortedPairs (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B.product B).filter (fun p => p.1 ≤ p.2)

theorem card_sortedPairs (B : Finset ℕ) :
    (sortedPairs B).card = (B.card + 1).choose 2 := by
  have hsplit :
      sortedPairs B =
        B.diag ∪ ((B.product B).filter (fun p => p.1 < p.2)) := by
    ext p
    rcases p with ⟨a, b⟩
    simp only [sortedPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_union, Finset.mem_diag]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      rcases lt_or_eq_of_le hab with hlt | heq
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inl ⟨ha, heq⟩
    · rintro (⟨ha, heq⟩ | ⟨⟨ha, hb⟩, hlt⟩)
      · subst b
        exact ⟨⟨ha, ha⟩, le_rfl⟩
      · exact ⟨⟨ha, hb⟩, le_of_lt hlt⟩
  have hdisj :
      Disjoint B.diag ((B.product B).filter (fun p => p.1 < p.2)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have heq := (Finset.mem_diag.mp hp).2
    have hlt := (Finset.mem_filter.mp hq).2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.diag_card,
    Finset.card_product_filter_lt]
  simpa using (Nat.choose_succ_succ' B.card 1).symm

/-- The triple (a,b,c) is encoded as ⟨c,(a,b)⟩.
The negative entry is first so cardinality is a direct fiber sum. -/
def signedDomain (A : Finset ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  A.sigma (fun c => sortedPairs (A.erase c))

theorem mem_signedDomain {A : Finset ℕ} {t : Σ _ : ℕ, ℕ × ℕ} :
    t ∈ signedDomain A ↔
      t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 ∈ A ∧
        t.2.1 ≤ t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 := by
  simp only [signedDomain, Finset.mem_sigma, sortedPairs, Finset.mem_filter,
    Finset.mem_product, Finset.mem_erase]
  constructor
  · rintro ⟨hc, ⟨⟨⟨hac, ha⟩, ⟨hbc, hb⟩⟩, hab⟩⟩
    exact ⟨ha, hb, hc, hab, Ne.symm hac, Ne.symm hbc⟩
  · rintro ⟨ha, hb, hc, hab, hca, hcb⟩
    exact ⟨hc, ⟨⟨⟨Ne.symm hca, ha⟩, ⟨Ne.symm hcb, hb⟩⟩, hab⟩⟩

theorem card_signedDomain_choose (A : Finset ℕ) :
    (signedDomain A).card = A.card * A.card.choose 2 := by
  rw [signedDomain, Finset.card_sigma]
  apply Finset.sum_const_nat
  intro c hc
  rw [card_sortedPairs, Finset.card_erase_add_one hc]

theorem twice_choose_two (k : ℕ) :
    2 * k.choose 2 = k * (k - 1) := by
  cases k with
  | zero => simp
  | succ n =>
      simpa [Nat.succ_eq_add_one, mul_comm] using
        (Nat.add_one_mul_choose_eq n 1).symm

theorem mul_choose_two (k : ℕ) :
    k * k.choose 2 = k ^ 2 * (k - 1) / 2 := by
  have htwice : (k * k.choose 2) * 2 = k ^ 2 * (k - 1) := by
    calc
      (k * k.choose 2) * 2 = k * (2 * k.choose 2) := by ring
      _ = k * (k * (k - 1)) := by rw [twice_choose_two]
      _ = k ^ 2 * (k - 1) := by ring
  rw [← htwice]
  omega

theorem card_signedDomain (A : Finset ℕ) :
    (signedDomain A).card = A.card ^ 2 * (A.card - 1) / 2 := by
  rw [card_signedDomain_choose, mul_choose_two]

def signedValue (t : Σ _ : ℕ, ℕ × ℕ) : ℤ :=
  (t.2.1 : ℤ) + (t.2.2 : ℤ) - (t.1 : ℤ)

theorem signedValue_injOn {A : Finset ℕ} (hB3 : IsB3 A) :
    Set.InjOn signedValue (signedDomain A) := by
  intro s hs t ht hval
  rcases s with ⟨c, a, b⟩
  rcases t with ⟨f, d, e⟩
  rcases mem_signedDomain.mp hs with ⟨ha, hb, hc, hab, hca, hcb⟩
  rcases mem_signedDomain.mp ht with ⟨hd, he, hf, hde, _, _⟩
  dsimp [signedValue] at hval
  have hsum : a + b + f = d + e + c := by omega
  obtain ⟨hcf, had, hbe⟩ :=
    signedTriple_unique_sorted hB3 ha hb hc hd he hf hsum hca hcb hab hde
  cases hcf
  cases had
  cases hbe
  rfl

def signedImage (A : Finset ℕ) : Finset ℤ :=
  (signedDomain A).image signedValue

theorem card_signedImage {A : Finset ℕ} (hB3 : IsB3 A) :
    (signedImage A).card = A.card ^ 2 * (A.card - 1) / 2 := by
  calc
    (signedImage A).card = (signedDomain A).card :=
      Finset.card_image_of_injOn (signedValue_injOn hB3)
    _ = A.card ^ 2 * (A.card - 1) / 2 := card_signedDomain A

theorem signedValue_ne_cast_of_mem
    {A : Finset ℕ} (hB3 : IsB3 A)
    {t : Σ _ : ℕ, ℕ × ℕ} (ht : t ∈ signedDomain A)
    {y : ℕ} (hy : y ∈ A) :
    signedValue t ≠ (y : ℤ) := by
  rcases t with ⟨c, a, b⟩
  rcases mem_signedDomain.mp ht with ⟨ha, hb, hc, _, hca, hcb⟩
  intro heq
  dsimp [signedValue] at heq
  have hsum : a + b + c = y + c + c := by omega
  obtain ⟨_, hpair⟩ :=
    signedTriple_unique hB3 ha hb hc hy hc hc hsum hca hcb
  have hcmem : c ∈ a ::ₘ b ::ₘ (0 : Multiset ℕ) := by
    rw [hpair]
    simp
  simpa [hca, hcb] using hcmem

theorem signedImage_disjoint_cast {A : Finset ℕ} (hB3 : IsB3 A) :
    Disjoint (signedImage A) (A.image (fun n : ℕ => (n : ℤ))) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  change x ∈ (signedDomain A).image signedValue at hx
  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨y, hy, hyeq⟩
  exact signedValue_ne_cast_of_mem hB3 ht hy hyeq.symm

end W34Signed
