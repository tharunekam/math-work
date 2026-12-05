import W96ProtectedGap

/-! Finite deletion for the simultaneous insertion of two new marks. -/

namespace W96PairDeletion

open W96ProtectedGap W96SumDeletion

/-- Simultaneously remove a finite list of large gaps and a finite list of
large sums. Every deletion occurs at or above half the common cutoff. -/
theorem large_label_deletion {T : Set ℕ} (hT : IsSidon T) (D P : Finset ℕ) (m : ℕ)
    (gapBound : ∀ d ∈ D, m ≤ 2*d) (sumBound : ∀ s ∈ P, m ≤ s) :
    ∃ R : Finset ℕ, R.card ≤ D.card+P.card ∧
      (∀ y ∈ R, y ∈ T ∧ m ≤ 2*y) ∧
      (∀ x ∈ T, ∀ y ∈ T \ (R : Set ℕ), x < y → y-x ∉ D) ∧
      ∀ x ∈ T \ (R : Set ℕ), ∀ y ∈ T \ (R : Set ℕ), x+y ∉ P := by
  obtain ⟨E, sub, size, hits⟩ := W96FiniteDeletion.upper_endpoints hT D
  obtain ⟨Q, qsize, endpoints⟩ := upper_sum_endpoints hT P
  let V := E.filter (fun y => m ≤ 2*y)
  have vsize : V.card ≤ D.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans size
  have keepQ {z : ℕ} (hz : z ∈ T \ ((V ∪ Q : Finset ℕ) : Set ℕ)) : z ∈ T \ (Q : Set ℕ) :=
    ⟨hz.1, fun hq => hz.2 (Finset.mem_union_right _ hq)⟩
  refine ⟨V ∪ Q, (Finset.card_union_le _ _).trans (Nat.add_le_add vsize qsize), ?_, ?_,
    fun _ hx _ hy => all_sums_avoid endpoints (keepQ hx) (keepQ hy)⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hv | hq
    · obtain ⟨he, hloc⟩ := Finset.mem_filter.mp hv
      exact ⟨sub he, hloc⟩
    · obtain ⟨ht, x, _, hxy, hp⟩ := (endpoints y).mp hq
      have h := sumBound (x+y) hp
      exact ⟨ht, by omega⟩
  · intro x hx y hy hxy hd
    have h := gapBound (y-x) hd
    have hv : y ∈ V := Finset.mem_filter.mpr ⟨hits x hx y hy.1 hxy hd, by omega⟩
    exact hy.2 (Finset.mem_union_left _ hv)

/-- Newly introduced gap labels, including the difference between the two new marks. -/
def pairGaps (F : Finset ℕ) (m n : ℕ) : Finset ℕ :=
  insert (n-m) (newGaps F m ∪ newGaps F n)

/-- Newly introduced sum labels, including both doubles and the sum of the new marks. -/
def pairSums (F : Finset ℕ) (m n : ℕ) : Finset ℕ :=
  insert (m+n) (newSums F m ∪ newSums F n)

private theorem card_newSums_le (F : Finset ℕ) (m : ℕ) : (newSums F m).card ≤ F.card+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

private theorem le_new_sum {F : Finset ℕ} {m s : ℕ} (hs : s ∈ newSums F m) : m ≤ s := by
  rcases Finset.mem_insert.mp hs with h | h
  · omega
  · obtain ⟨f, _, he⟩ := Finset.mem_image.mp h
    omega

/-- If the mutual difference of two separated new marks was missing from the
tail, every new finite-part gap and sum can be removed from the tail at cost
at most four deletions per old finite mark plus three further deletions. -/
theorem pair_label_deletion {T : Set ℕ} (hT : IsSidon T) (F : Finset ℕ) {m n : ℕ}
    (hmn : m ≤ n) (far : ∀ f ∈ F, 2*f ≤ m)
    (missing : ∀ x ∈ T, ∀ y ∈ T, x < y → y-x ≠ n-m) :
    ∃ R : Finset ℕ, R.card ≤ 4*F.card+3 ∧
      (∀ y ∈ R, y ∈ T ∧ m ≤ 2*y) ∧
      (∀ x ∈ T, ∀ y ∈ T \ (R : Set ℕ), x < y → y-x ∉ pairGaps F m n) ∧
      ∀ x ∈ T \ (R : Set ℕ), ∀ y ∈ T \ (R : Set ℕ), x+y ∉ pairSums F m n := by
  let D := newGaps F m ∪ newGaps F n
  have gapBound (d : ℕ) (hd : d ∈ D) : m ≤ 2*d := by
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨f, hf, he⟩ := Finset.mem_image.mp h
      have bound := far f hf
      omega
    · obtain ⟨f, hf, he⟩ := Finset.mem_image.mp h
      have bound := far f hf
      omega
  have sumBound (s : ℕ) (hs : s ∈ pairSums F m n) : m ≤ s := by
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · rcases Finset.mem_union.mp h with hm | hn
      · exact le_new_sum hm
      · exact hmn.trans (le_new_sum hn)
  obtain ⟨R, size, loc, gaps, sums⟩ :=
    large_label_deletion hT D (pairSums F m n) m gapBound sumBound
  refine ⟨R, ?_, loc, ?_, sums⟩
  · have dm : (newGaps F m).card ≤ F.card := Finset.card_image_le
    have dn : (newGaps F n).card ≤ F.card := Finset.card_image_le
    have dsize : D.card ≤ (newGaps F m).card+(newGaps F n).card := Finset.card_union_le _ _
    have pm := card_newSums_le F m
    have pn := card_newSums_le F n
    have pu := Finset.card_union_le (newSums F m) (newSums F n)
    have ps : (pairSums F m n).card ≤ (newSums F m ∪ newSums F n).card+1 :=
      Finset.card_insert_le _ _
    omega
  · intro x hx y hy hxy bad
    rcases Finset.mem_insert.mp bad with h | h
    · exact missing x hx y hy.1 hxy h
    · exact gaps x hx y hy hxy h

end W96PairDeletion
