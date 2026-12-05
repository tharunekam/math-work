import TradeTransversals

namespace EFLTrades

open Finset

/-- In a deficient packing, orient a nonzero trade so that its negative
    leaders form the smaller sign class, then bound the uncovered lines
    by the number of ordered distinct pairs in half the leaders. -/
theorem packing_deficit_smaller_class {n r : ℕ}
    (K U : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ)
    (hr : 2 ≤ r) (rank : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K ∪ U, ∀ B ∈ K ∪ U, A ≠ B → (A ∩ B).card ≤ 1)
    (separate : Disjoint K U) (hits : ∀ A ∈ K, ∀ B ∈ U, (A ∩ B).Nonempty)
    (total : ∑ B ∈ K, w B = 0)
    (balance : ∀ x : Fin n, ∑ B ∈ K.filter (x ∈ ·), w B = 0)
    (nonzero : ∃ A ∈ K, w A ≠ 0) (deficit : n < U.card + K.card) :
    n < K.card + (K.card / 2) * (K.card / 2 - 1) := by
  classical
  let P := K.filter fun A => 0 < w A
  let N := K.filter fun A => w A < 0
  have posSome : ∃ A ∈ K, 0 < w A := by
    by_contra! hn
    obtain ⟨A, ha, hne⟩ := nonzero
    have hsum : 0 < ∑ D ∈ K, -w D :=
      sum_pos' (fun D hD => neg_nonneg.mpr (hn D hD))
        ⟨A, ha, neg_pos.mpr (lt_of_le_of_ne (hn A ha) hne)⟩
    rw [sum_neg_distrib, total, neg_zero] at hsum
    exact (lt_irrefl 0) hsum
  have dis : Disjoint P N := by
    apply disjoint_left.mpr
    intro A hAP hAN
    exact (not_lt_of_ge (mem_filter.mp hAP).2.le) (mem_filter.mp hAN).2
  have sub : P ∪ N ⊆ K := by
    intro A hA
    rcases mem_union.mp hA with h | h <;> exact (mem_filter.mp h).1
  have sizes := card_le_card sub
  rw [card_union_of_disjoint dis] at sizes
  have finish (q : ℕ) (small : q ≤ K.card / 2) (bound : U.card + q ≤ q * q) :
      n < K.card + (K.card / 2) * (K.card / 2 - 1) := by
    have first : U.card ≤ q * (q - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    have last := first.trans (Nat.mul_le_mul small (Nat.sub_le_sub_right small 1))
    omega
  by_cases hn : N.card ≤ P.card
  · exact finish N.card (by omega)
      (uncovered_trade_bound K U w hr rank linear separate hits total balance posSome)
  · obtain ⟨A, ha, hp⟩ := posSome
    have hsize : 0 < A.card := by have := rank A ha; omega
    obtain ⟨x, hx⟩ := card_pos.mp hsize
    obtain ⟨B, hb, hneg, _⟩ := negative_block_at K w balance ha hp hx
    have otherPositive : ∃ C ∈ K, 0 < -w C := ⟨B, hb, neg_pos.mpr hneg⟩
    have otherTotal : ∑ C ∈ K, -w C = 0 := by rw [sum_neg_distrib, total, neg_zero]
    have otherBalance (x : Fin n) : ∑ C ∈ K.filter (x ∈ ·), -w C = 0 := by
      rw [sum_neg_distrib, balance, neg_zero]
    apply finish P.card (by omega)
    simpa only [P, neg_lt_zero] using (uncovered_trade_bound K U (fun C => -w C)
      hr rank linear separate hits otherTotal otherBalance otherPositive)

/-- At the order cutoff of the registered high-rank branches this rules
out both the endpoint 2r and its successor. -/
theorem high_rank_leader_cutoff {n k r : ℕ} (hr : 3 ≤ r)
    (order : 2 * r * r - r ≤ n)
    (bound : n < k + (k / 2) * (k / 2 - 1)) : 2 * r + 2 ≤ k := by
  by_contra! h
  have half : k / 2 ≤ r := by omega
  have product := Nat.mul_le_mul half (Nat.sub_le_sub_right half 1)
  have expand : r * (r - 1) = r * r - r := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have rlarge : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have twice : 2 * r * r = 2 * (r * r) := Nat.mul_assoc _ _ _
  omega

end EFLTrades
