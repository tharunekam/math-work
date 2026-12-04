import W34SignedPairCounts

/-!
# Pair capacities for a proper B3 block family

The four signed role classes are disjoint because each block has disjoint
positive and negative parts. Their exact atom capacities imply the unsigned
pair bound used by all-good-block pruning.
-/

open scoped BigOperators

namespace W34SignedPairCapacity

open W34MixedTriples W34Pruning W34PackingFamily W34IncidenceBasic
open W34SignedPairCounts

/-- A fixed positive-positive pair consumes three of its m-2 atom slots per block. -/
theorem positive_pair_block_capacity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    3 * (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card ≤ A.card - 2 := by
  let G := F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)
  have hG : G ⊆ properBlocks A t := (Finset.filter_subset _ F).trans hF
  have hCap := sum_filtered_block_cards_le hB3 hG
    (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)
  have hSum :
      (∑ B ∈ G, ((blockAtoms B.1 B.2).filter
        (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)).card) =
          3 * G.card := by
    calc
      _ = ∑ _B ∈ G, 3 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBF, hiB, hjB⟩
        rcases mem_properBlocks.mp (hF hBF) with ⟨_, _, hcP, hcQ, _, _⟩
        rw [card_block_positive_pair hiB hjB hij, hcQ]
      _ = G.card * 3 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := by ring
  rw [hSum, card_universe_positive_pair hi hj hij] at hCap
  exact hCap

/-- A fixed negative-negative pair consumes three of its m-2 atom slots per block. -/
theorem negative_pair_block_capacity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    3 * (F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card ≤ A.card - 2 := by
  let G := F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)
  have hG : G ⊆ properBlocks A t := (Finset.filter_subset _ F).trans hF
  have hCap := sum_filtered_block_cards_le hB3 hG
    (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)
  have hSum :
      (∑ B ∈ G, ((blockAtoms B.1 B.2).filter
        (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)).card) =
          3 * G.card := by
    calc
      _ = ∑ _B ∈ G, 3 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBF, hiB, hjB⟩
        rcases mem_properBlocks.mp (hF hBF) with ⟨_, _, hcP, hcQ, _, _⟩
        rw [card_block_negative_pair hiB hjB hij, hcP]
      _ = G.card * 3 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := by ring
  rw [hSum, card_universe_negative_pair hi hj hij] at hCap
  exact hCap

/-- A fixed opposite-sign pair consumes four of its 2(m-2) atom slots per block. -/
theorem opposite_pair_block_capacity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    4 * (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card ≤ 2 * (A.card - 2) := by
  let G := F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)
  have hG : G ⊆ properBlocks A t := (Finset.filter_subset _ F).trans hF
  have hCap := sum_filtered_block_cards_le hB3 hG
    (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)
  have hSum :
      (∑ B ∈ G, ((blockAtoms B.1 B.2).filter
        (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)).card) =
          4 * G.card := by
    calc
      _ = ∑ _B ∈ G, 4 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBF, hiB, hjB⟩
        rcases mem_properBlocks.mp (hF hBF) with ⟨_, _, hcP, hcQ, _, _⟩
        rw [card_block_opposite_pair hiB hjB, hcP, hcQ]
      _ = G.card * 4 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := by ring
  rw [hSum, card_universe_opposite_pair hi hj hij] at hCap
  exact hCap

/-- Summing all four signed roles gives the exact pair-capacity input for pruning. -/
theorem underlying_pair_block_capacity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    3 * (F.filter
      (fun B => i ∈ B.1 ∪ B.2 ∧ j ∈ B.1 ∪ B.2)).card ≤ 5 * (A.card - 2) := by
  have hCard :
      (F.filter (fun B => i ∈ B.1 ∪ B.2 ∧ j ∈ B.1 ∪ B.2)).card =
        (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card +
          (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card +
          (F.filter (fun B => j ∈ B.1 ∧ i ∈ B.2)).card +
          (F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B hB
    rcases mem_properBlocks.mp (hF hB) with ⟨_, _, _, _, hDisj, _⟩
    have hI : ¬ (i ∈ B.1 ∧ i ∈ B.2) :=
      fun h => Finset.disjoint_left.mp hDisj h.1 h.2
    have hJ : ¬ (j ∈ B.1 ∧ j ∈ B.2) :=
      fun h => Finset.disjoint_left.mp hDisj h.1 h.2
    simp only [Finset.mem_union]
    by_cases hiP : i ∈ B.1 <;> by_cases hiQ : i ∈ B.2 <;>
      by_cases hjP : j ∈ B.1 <;> by_cases hjQ : j ∈ B.2 <;> simp_all
  have hPP := positive_pair_block_capacity hB3 hF hi hj hij
  have hNN := negative_pair_block_capacity hB3 hF hi hj hij
  have hPN := opposite_pair_block_capacity hB3 hF hi hj hij
  have hNP := opposite_pair_block_capacity hB3 hF hj hi (Ne.symm hij)
  have hCross :
      (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card +
        (F.filter (fun B => j ∈ B.1 ∧ i ∈ B.2)).card ≤ A.card - 2 := by
    omega
  omega

end W34SignedPairCapacity
