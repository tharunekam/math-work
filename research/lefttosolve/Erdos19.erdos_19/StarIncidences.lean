import InjectiveStarLists

namespace W64.PairPalette

open Finset

/-- The full pencil of pairs and heavy lines at a point fits on the other n−1 points. -/
theorem heavy_pair_incidence {n : ℕ} (P H : Finset (Finset (Fin n)))
    (pair : ∀ a ∈ P, a.card = 2) (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (u : Fin n) :
    2 * (H.filter fun a => u ∈ a).card + (P.filter fun a => u ∈ a).card + 1 ≤ n := by
  classical
  let Q := P.filter fun a => u ∈ a
  let B := H.filter fun a => u ∈ a
  have sep : Disjoint Q B := by
    apply disjoint_left.mpr
    intro a hp hh
    have small := pair a (mem_filter.mp hp).1
    have big := large a (mem_filter.mp hh).1
    omega
  have data (a) (ha : a ∈ Q ∪ B) : a ∈ P ∪ H ∧ u ∈ a := by
    rcases mem_union.mp ha with hp | hh
    · exact ⟨mem_union_left _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    · exact ⟨mem_union_right _ (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩
  have apart : ((Q ∪ B : Finset _) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.erase u) := by
    intro a ha b hb hne
    exact erased_disjoint (data a ha).2 (data b hb).2 (linear a (data a ha).1 b (data b hb).1 hne)
  have sub : (Q ∪ B).biUnion (fun a => a.erase u) ⊆ univ.erase u := by
    intro x hx
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ x⟩
  have cp := card_le_card sub
  rw [card_biUnion apart, sum_union sep, card_erase_of_mem (mem_univ u), card_univ,
    Fintype.card_fin] at cp
  have qcount : (∑ a ∈ Q, (a.erase u).card) = Q.card := calc
    _ = ∑ _a ∈ Q, 1 := by
      apply sum_congr rfl
      intro a ha
      rw [card_erase_of_mem (mem_filter.mp ha).2, pair a (mem_filter.mp ha).1]
    _ = _ := by simp
  have bcount : 2 * B.card ≤ ∑ a ∈ B, (a.erase u).card := calc
    _ = ∑ _a ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      rw [card_erase_of_mem (mem_filter.mp ha).2]
      have big := large a (mem_filter.mp ha).1
      omega
  change 2 * B.card + Q.card + 1 ≤ n
  have pos := u.isLt
  omega

/-- Replacing membership in a pair by its two oriented endpoints preserves
the degree at each point. -/
theorem oriented_pair_filter {n : ℕ} (P : Finset (Finset (Fin n)))
    (tail head : Finset (Fin n) → Fin n) (shape : ∀ a ∈ P, a = {tail a, head a})
    (u : Fin n) :
    P.filter (fun a => tail a = u ∨ head a = u) = P.filter (fun a => u ∈ a) := by
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rw [shape a ha]
    simpa only [mem_insert, mem_singleton, eq_comm] using h
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rw [shape a ha] at h
    simpa only [mem_insert, mem_singleton, eq_comm] using h

end W64.PairPalette
