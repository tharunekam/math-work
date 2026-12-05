import IncidenceTrades

namespace EFLTrades

open Finset

variable {α : Type*} [DecidableEq α]

/-- Every point of a positive block is paid for by a different available
    negative block, since each negative block covers at most one point. -/
private theorem card_le_opposite (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    {A : Finset α} (hA : A ∈ K) (hp : 0 < weight A) :
    A.card ≤ (K.filter fun B => weight B < 0).card := by
  classical
  let N := K.filter fun B => weight B < 0
  have hsub : A ⊆ N.biUnion (fun B => B ∩ A) := by
    intro x hx
    obtain ⟨B, hB, hn, hxB⟩ := negative_block_at K weight balance hA hp hx
    exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hn⟩, mem_inter.mpr ⟨hxB, hx⟩⟩
  have hmeet (B : Finset α) (hB : B ∈ N) : (B ∩ A).card ≤ 1 := by
    obtain ⟨hBK, hn⟩ := mem_filter.mp hB
    exact linear B hBK A hA (fun e => (not_lt_of_ge hp.le) (e ▸ hn))
  have hcard := (card_le_card hsub).trans (card_biUnion_le_card_mul N
    (fun B => B ∩ A) 1 hmeet)
  simpa only [mul_one, N] using hcard

/-- At equality in the minimum-rank trade bound both signs occur exactly
    r times and all blocks have size r. In particular two of the negative
    blocks are distinct disjoint r-sets. -/
theorem two_disjoint_of_endpoint (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (r : ℕ) (hr : 3 ≤ r) (minrank : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (total : ∑ B ∈ K, weight B = 0) (nonzero : ∃ B ∈ K, weight B ≠ 0)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    (endpoint : K.card = 2 * r) :
    ∃ A ∈ K, ∃ B ∈ K, A ≠ B ∧ A.card = r ∧ B.card = r ∧ Disjoint A B := by
  classical
  let P := K.filter fun B => 0 < weight B
  let N := K.filter fun B => weight B < 0
  have hnegBal (x : α) : ∑ D ∈ K.filter (x ∈ ·), -weight D = 0 := by
    rw [sum_neg_distrib, balance, neg_zero]
  have posSome : ∃ A ∈ K, 0 < weight A := by
    by_contra! hn
    obtain ⟨A, hA, hne⟩ := nonzero
    have hnegA : weight A < 0 := lt_of_le_of_ne (hn A hA) hne
    have hsum : 0 < ∑ D ∈ K, -weight D :=
      sum_pos' (fun D hD => neg_nonneg.mpr (hn D hD)) ⟨A, hA, neg_pos.mpr hnegA⟩
    rw [sum_neg_distrib, total, neg_zero] at hsum
    exact (lt_irrefl 0) hsum
  have posBound : ∀ A ∈ K, 0 < weight A → A.card ≤ N.card :=
    fun _ hA hp => card_le_opposite K weight linear balance hA hp
  have negBound : ∀ A ∈ K, weight A < 0 → A.card ≤ P.card := by
    intro A hA hn
    simpa only [neg_lt_zero, P] using
      (card_le_opposite K (fun D => -weight D) linear hnegBal hA (neg_pos.mpr hn))
  obtain ⟨C, hC, hp⟩ := posSome
  have hcn : 0 < C.card := by have := minrank C hC; omega
  obtain ⟨x, hx⟩ := card_pos.mp hcn
  obtain ⟨D, hD, hn, _⟩ := negative_block_at K weight balance hC hp hx
  have hN := (minrank C hC).trans (posBound C hC hp)
  have hP := (minrank D hD).trans (negBound D hD hn)
  have dis : Disjoint P N := by
    apply disjoint_left.mpr
    intro A hAP hAN
    exact (not_lt_of_ge (mem_filter.mp hAP).2.le) (mem_filter.mp hAN).2
  have sub : P ∪ N ⊆ K := by
    intro A hA
    rcases mem_union.mp hA with h | h <;> exact (mem_filter.mp h).1
  have sizes := card_le_card sub
  rw [card_union_of_disjoint dis] at sizes
  have hNeq : N.card = r := by omega
  have hPeq : P.card = r := by omega
  have tight : ∀ A ∈ K, 0 < weight A → A.card = N.card := by
    intro A hA hs
    have := minrank A hA
    have := posBound A hA hs
    omega
  obtain ⟨A, hA, B, hB, hab⟩ := one_lt_card.mp (show 1 < N.card by omega)
  obtain ⟨hAK, hnA⟩ := mem_filter.mp hA
  obtain ⟨hBK, hnB⟩ := mem_filter.mp hB
  have negSize : ∀ A ∈ K, weight A < 0 → A.card = r := by
    intro A hA h
    exact le_antisymm ((negBound A hA h).trans hPeq.le) (minrank A hA)
  exact ⟨A, hAK, B, hBK, hab, negSize A hAK hnA, negSize B hBK hnB,
    disjoint_negative_of_tight K weight linear balance tight hAK hBK hnA hnB hab⟩

end EFLTrades
