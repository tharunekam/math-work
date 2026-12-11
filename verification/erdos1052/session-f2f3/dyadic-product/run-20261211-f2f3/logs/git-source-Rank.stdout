import lemmas.DyadicRankF2f3.Count
import lemmas.DyadicRankF2f3.Layers
import lemmas.DyadicRankF2f3.Order

/-!
# Dyadic rank budgets for arbitrary finite lists

This completes the numerical rank-budget component of W154's
DYADIC-SUBTREE-TAIL argument. Sorting is internal to the proof; neither
 distinctness nor an ordering of the supplied ranks is assumed. The statements
use exact integer-scaled masses and do not assume any supplier-forest theorem.

Original mathematical argument and gap estimates: W154.
Tail-count and rank-sum formalization: sess-20261211-2242-f2f3.
-/

namespace DyadicRankF2f3

theorem mass_perm (H : Nat) {left right : List Nat} (hp : left.Perm right) :
    mass H left = mass H right :=
  sum_eq_of_perm (hp.map (fun h => 2 ^ (H - h)))

theorem tailCount_perm (j : Nat) {left right : List Nat} (hp : left.Perm right) :
    tailCount left j = tailCount right j :=
  (hp.filter (fun h => j < h)).length_eq

/-- The weak tail-count bound, without any ordering hypothesis. -/
theorem tail_count_lower_unordered (ranks : List Nat) (H L j : Nat)
    (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H ranks) :
    L - j ≤ tailCount ranks j := by
  obtain ⟨ordered, hp, hs⟩ := ordered_perm ranks
  have hm := mass_perm H hp
  have ht := tailCount_perm j hp
  rw [← ht]
  apply tail_count_lower ordered H L j hs
  · rwa [hm]
  · exact hLH
  · exact hjL
  · rwa [hm]

/-- The strict tail-count bound, without any ordering hypothesis. -/
theorem tail_count_strict_unordered (ranks : List Nat) (H L j : Nat)
    (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) < mass H ranks) :
    L - j < tailCount ranks j := by
  obtain ⟨ordered, hp, hs⟩ := ordered_perm ranks
  have hm := mass_perm H hp
  have ht := tailCount_perm j hp
  rw [← ht]
  apply tail_count_strict ordered H L j hs
  · rwa [hm]
  · exact hLH
  · exact hjL
  · rwa [hm]

/-- A mass within one dyadic unit of 1 forces a triangular total rank. -/
theorem dyadic_rank_budget (ranks : List Nat) (H L : Nat)
    (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H ranks) :
    L ≤ ranks.length ∧ L * (L + 1) ≤ 2 * ranks.sum := by
  have tails := tail_count_lower_unordered ranks H L
  have first := tails 0 below hLH (Nat.zero_le _) near
  have length_le := List.length_filter_le (fun h : Nat => 0 < h) ranks
  constructor
  · simp only [Nat.sub_zero, tailCount] at first
    omega
  · apply rank_sum_of_tail_counts ranks L
    intro j hj
    exact tails j below hLH (Nat.le_of_lt hj) near

/-- Strictly crossing the threshold forces an additional complete layer. -/
theorem dyadic_rank_budget_strict (ranks : List Nat) (H L : Nat)
    (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H)
    (near : 2 ^ H - 2 ^ (H - L) < mass H ranks) :
    L + 1 ≤ ranks.length ∧ (L + 1) * (L + 2) ≤ 2 * ranks.sum := by
  have tails := tail_count_strict_unordered ranks H L
  have first := tails 0 below hLH (Nat.zero_le _) near
  have length_le := List.length_filter_le (fun h : Nat => 0 < h) ranks
  constructor
  · simp only [Nat.sub_zero, tailCount] at first
    omega
  · apply rank_sum_of_strict_tail_counts ranks L
    intro j hj
    exact tails j below hLH hj near

end DyadicRankF2f3
