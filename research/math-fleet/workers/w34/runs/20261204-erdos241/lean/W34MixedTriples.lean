import W34SignedCount
import W34SignedPacking

/-!
# Mixed signed triples of a proper block

The two tags distinguish two positive entries from two negative entries.
A proper block has eighteen atoms, all lying in an explicitly counted universe.
-/

open scoped BigOperators

namespace W34MixedTriples

abbrev Triple := Σ _ : ℕ, ℕ × ℕ
abbrev Atom := Triple ⊕ Triple

def strictPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2)

theorem card_strictPairs (A : Finset ℕ) :
    (strictPairs A).card = A.card.choose 2 := by
  exact Finset.card_product_filter_lt A

def properDomain (A : Finset ℕ) : Finset Triple :=
  A.sigma (fun c => strictPairs (A.erase c))

theorem mem_properDomain {A : Finset ℕ} {t : Triple} :
    t ∈ properDomain A ↔
      t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 ∈ A ∧
      t.2.1 < t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 := by
  simp only [properDomain, Finset.mem_sigma, strictPairs, Finset.mem_filter,
    Finset.mem_product, Finset.mem_erase]
  constructor
  · rintro ⟨hc, ⟨⟨⟨hac, ha⟩, ⟨hbc, hb⟩⟩, hab⟩⟩
    exact ⟨ha, hb, hc, hab, Ne.symm hac, Ne.symm hbc⟩
  · rintro ⟨ha, hb, hc, hab, hca, hcb⟩
    exact ⟨hc, ⟨⟨⟨Ne.symm hca, ha⟩, ⟨Ne.symm hcb, hb⟩⟩, hab⟩⟩

theorem card_properDomain (A : Finset ℕ) :
    (properDomain A).card = A.card * (A.card - 1).choose 2 := by
  rw [properDomain, Finset.card_sigma]
  apply Finset.sum_const_nat
  intro c hc
  rw [card_strictPairs, Finset.card_erase_of_mem hc]

def universeAtoms (A : Finset ℕ) : Finset Atom :=
  (properDomain A).disjSum (properDomain A)

theorem card_universeAtoms (A : Finset ℕ) :
    (universeAtoms A).card = A.card * (A.card - 1) * (A.card - 2) := by
  rw [universeAtoms, Finset.card_disjSum, card_properDomain]
  have hchoose := W34Signed.twice_choose_two (A.card - 1)
  have hsub : A.card - 1 - 1 = A.card - 2 := by omega
  rw [hsub] at hchoose
  calc
    A.card * (A.card - 1).choose 2 +
        A.card * (A.card - 1).choose 2 =
        A.card * (2 * (A.card - 1).choose 2) := by ring
    _ = _ := by rw [hchoose]; ring

def blockDomain (P Q : Finset ℕ) : Finset Triple :=
  Q.sigma (fun _ => strictPairs P)

theorem card_blockDomain (P Q : Finset ℕ) :
    (blockDomain P Q).card = Q.card * P.card.choose 2 := by
  simp [blockDomain, Finset.card_sigma, card_strictPairs]

def blockAtoms (P Q : Finset ℕ) : Finset Atom :=
  (blockDomain P Q).disjSum (blockDomain Q P)

theorem card_blockAtoms {P Q : Finset ℕ}
    (hcP : P.card = 3) (hcQ : Q.card = 3) :
    (blockAtoms P Q).card = 18 := by
  simp [blockAtoms, card_blockDomain, hcP, hcQ]

theorem mem_blockDomain {P Q : Finset ℕ} {t : Triple} :
    t ∈ blockDomain P Q ↔
      t.2.1 ∈ P ∧ t.2.2 ∈ P ∧ t.1 ∈ Q ∧ t.2.1 < t.2.2 := by
  simp only [blockDomain, Finset.mem_sigma, strictPairs, Finset.mem_filter,
    Finset.mem_product]
  tauto

theorem blockDomain_subset_properDomain {A P Q : Finset ℕ}
    (hPA : P ⊆ A) (hQA : Q ⊆ A) (hPQ : Disjoint P Q) :
    blockDomain P Q ⊆ properDomain A := by
  intro t ht
  rcases mem_blockDomain.mp ht with ⟨ha, hb, hc, hab⟩
  apply mem_properDomain.mpr
  refine ⟨hPA ha, hPA hb, hQA hc, hab, ?_, ?_⟩
  · intro heq
    exact (Finset.disjoint_left.mp hPQ) (heq.symm ▸ ha) hc
  · intro heq
    exact (Finset.disjoint_left.mp hPQ) (heq.symm ▸ hb) hc

theorem blockAtoms_subset_universeAtoms {A P Q : Finset ℕ}
    (hPA : P ⊆ A) (hQA : Q ⊆ A) (hPQ : Disjoint P Q) :
    blockAtoms P Q ⊆ universeAtoms A := by
  exact Finset.disjSum_mono
    (blockDomain_subset_properDomain hPA hQA hPQ)
    (blockDomain_subset_properDomain hQA hPA hPQ.symm)

theorem blocks_eq_of_shared_domain
    {A P Q P' Q' : Finset ℕ} (hB3 : W34Signed.IsB3 A)
    (hPA : P ⊆ A) (hQA : Q ⊆ A)
    (hP'A : P' ⊆ A) (hQ'A : Q' ⊆ A)
    (hPQ : Disjoint P Q)
    (hcP : P.card = 3) (hcQ : Q.card = 3)
    (hcP' : P'.card = 3) (hcQ' : Q'.card = 3)
    (hsum : (∑ x ∈ P, x) + (∑ x ∈ Q', x) =
      (∑ x ∈ P', x) + (∑ x ∈ Q, x))
    {t : Triple} (ht : t ∈ blockDomain P Q)
    (ht' : t ∈ blockDomain P' Q') :
    P = P' ∧ Q = Q' := by
  rcases mem_blockDomain.mp ht with ⟨ha, hb, hc, hab⟩
  rcases mem_blockDomain.mp ht' with ⟨ha', hb', hc', _⟩
  apply W34SignedPacking.blocks_eq_of_shared_card_three hB3 hPA hQA hP'A hQ'A
    hPQ hcP hcQ hcP' hcQ' (I := {t.2.1, t.2.2}) (J := {t.1})
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact (Finset.mem_singleton.mp hx).symm ▸ hb
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha'
    · exact Finset.mem_singleton.mp hx ▸ hb'
  · intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ hc
  · intro x hx
    exact Finset.mem_singleton.mp hx ▸ hc'
  · simp [ne_of_lt hab]
  · exact hsum

end W34MixedTriples
