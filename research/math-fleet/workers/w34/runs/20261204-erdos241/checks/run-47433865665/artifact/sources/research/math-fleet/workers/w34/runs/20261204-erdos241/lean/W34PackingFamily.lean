import W34MixedTriples

/-!
# Proper shifted block families and their exact mixed-triple deficit

This module assembles the B3 overlap lemma with the eighteen-atom count.
It does not yet prove the positive-density covariance contradiction.
-/

open scoped BigOperators

namespace W34PackingFamily

open W34MixedTriples

abbrev Block := Finset ℕ × Finset ℕ

def properBlocks (A : Finset ℕ) (t : ℤ) : Finset Block :=
  ((Finset.powersetCard 3 A) ×ˢ (Finset.powersetCard 3 A)).filter
    (fun B => Disjoint B.1 B.2 ∧
      ((B.1.sum id : ℕ) : ℤ) - ((B.2.sum id : ℕ) : ℤ) = t)

theorem mem_properBlocks {A : Finset ℕ} {t : ℤ} {B : Block} :
    B ∈ properBlocks A t ↔
      B.1 ⊆ A ∧ B.2 ⊆ A ∧ B.1.card = 3 ∧ B.2.card = 3 ∧
      Disjoint B.1 B.2 ∧
      ((B.1.sum id : ℕ) : ℤ) - ((B.2.sum id : ℕ) : ℤ) = t := by
  simp only [properBlocks, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powersetCard]
  tauto

theorem properBlocks_mono {A A' : Finset ℕ} (hA : A ⊆ A') (t : ℤ) :
    properBlocks A t ⊆ properBlocks A' t := by
  intro B hB
  rcases mem_properBlocks.mp hB with ⟨hP, hQ, hcP, hcQ, hPQ, hs⟩
  exact mem_properBlocks.mpr ⟨hP.trans hA, hQ.trans hA, hcP, hcQ, hPQ, hs⟩

def coveredAtoms (F : Finset Block) : Finset Atom :=
  F.biUnion (fun B => blockAtoms B.1 B.2)

theorem blockAtoms_disjoint_of_ne
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {B B' : Block} (hB : B ∈ properBlocks A t)
    (hB' : B' ∈ properBlocks A t) (hne : B ≠ B') :
    Disjoint (blockAtoms B.1 B.2) (blockAtoms B'.1 B'.2) := by
  rcases mem_properBlocks.mp hB with ⟨hPA, hQA, hcP, hcQ, hPQ, hshift⟩
  rcases mem_properBlocks.mp hB' with ⟨hP'A, hQ'A, hcP', hcQ', _, hshift'⟩
  have hsum : (∑ x ∈ B.1, x) + (∑ x ∈ B'.2, x) =
      (∑ x ∈ B'.1, x) + (∑ x ∈ B.2, x) := by
    change B.1.sum id + B'.2.sum id = B'.1.sum id + B.2.sum id
    omega
  apply Finset.disjoint_left.mpr
  intro atom ha ha'
  cases atom with
  | inl z =>
      have hz : z ∈ blockDomain B.1 B.2 := Finset.inl_mem_disjSum.mp ha
      have hz' : z ∈ blockDomain B'.1 B'.2 := Finset.inl_mem_disjSum.mp ha'
      obtain ⟨hP, hQ⟩ :=
        blocks_eq_of_shared_domain hB3 hPA hQA hP'A hQ'A hPQ
          hcP hcQ hcP' hcQ' hsum hz hz'
      exact hne (Prod.ext hP hQ)
  | inr z =>
      have hz : z ∈ blockDomain B.2 B.1 := Finset.inr_mem_disjSum.mp ha
      have hz' : z ∈ blockDomain B'.2 B'.1 := Finset.inr_mem_disjSum.mp ha'
      have hsum' : (∑ x ∈ B.2, x) + (∑ x ∈ B'.1, x) =
          (∑ x ∈ B'.2, x) + (∑ x ∈ B.1, x) := by omega
      obtain ⟨hQ, hP⟩ :=
        blocks_eq_of_shared_domain hB3 hQA hPA hQ'A hP'A hPQ.symm
          hcQ hcP hcQ' hcP' hsum' hz hz'
      exact hne (Prod.ext hP hQ)

theorem coveredAtoms_subset_universeAtoms
    {A : Finset ℕ} {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) :
    coveredAtoms F ⊆ universeAtoms A := by
  intro atom hatom
  rcases Finset.mem_biUnion.mp hatom with ⟨B, hB, ha⟩
  rcases mem_properBlocks.mp (hF hB) with ⟨hP, hQ, _, _, hPQ, _⟩
  exact blockAtoms_subset_universeAtoms hP hQ hPQ ha

theorem card_coveredAtoms
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t) :
    (coveredAtoms F).card = 18 * F.card := by
  have hpair : (↑F : Set Block).PairwiseDisjoint
      (fun B => blockAtoms B.1 B.2) := by
    intro B hB B' hB' hne
    exact blockAtoms_disjoint_of_ne hB3 (hF hB) (hF hB') hne
  calc
    _ = ∑ B ∈ F, (blockAtoms B.1 B.2).card := Finset.card_biUnion hpair
    _ = ∑ _B ∈ F, 18 := by
      apply Finset.sum_congr rfl
      intro B hB
      rcases mem_properBlocks.mp (hF hB) with ⟨_, _, hcP, hcQ, _, _⟩
      exact card_blockAtoms hcP hcQ
    _ = _ := by simp [Nat.mul_comm]

theorem block_count_bound
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t) :
    18 * F.card ≤ A.card * (A.card - 1) * (A.card - 2) := by
  have h := Finset.card_le_card (coveredAtoms_subset_universeAtoms hF)
  rwa [card_coveredAtoms hB3 hF, card_universeAtoms] at h

theorem uncovered_card_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t) :
    (universeAtoms A \ coveredAtoms F).card + 18 * F.card =
      A.card * (A.card - 1) * (A.card - 2) := by
  have h := Finset.card_sdiff_add_card_eq_card
    (coveredAtoms_subset_universeAtoms hF)
  rwa [card_coveredAtoms hB3 hF, card_universeAtoms] at h

end W34PackingFamily
