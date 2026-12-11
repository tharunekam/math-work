import Init

/-!
# From tail counts to a triangular rank budget

This is the finite summation step in W154's dyadic supplier-subtree argument.
The proof uses only natural-number lists. It assumes the tail-count bounds
explicitly; the dyadic mass hypotheses are handled in the separate Count module.

Formalization: sess-20261211-2242-f2f3.
-/

namespace DyadicRankF2f3

/-- The triangular number, expressed recursively without natural division. -/
def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

theorem twice_triangle (n : Nat) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangle, Nat.mul_add, ih, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- Decreasing every positive rank shifts every tail cutoff by one. -/
theorem pred_tail_count (ranks : List Nat) (j : Nat) :
    ((ranks.map (fun h => h - 1)).filter (fun h => j < h)).length =
      (ranks.filter (fun h => j + 1 < h)).length := by
  induction ranks with
  | nil => rfl
  | cons h ranks ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hj : j + 1 < h
    · have hp : j < h - 1 := by omega
      simp [hj, hp, ih]
    · have hp : ¬ j < h - 1 := by omega
      simp [hj, hp, ih]

/-- Removing one unit from each positive rank separates the first layer. -/
theorem pred_sum_add_count (ranks : List Nat) :
    (ranks.map (fun h => h - 1)).sum +
      (ranks.filter (fun h => 0 < h)).length = ranks.sum := by
  induction ranks with
  | nil => rfl
  | cons h ranks ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hh : 0 < h
    · simp only [hh, decide_true, List.length_cons, ite_true]
      omega
    · have hz : h = 0 := by omega
      simp only [hz, Nat.lt_irrefl, decide_false, Nat.zero_sub,
        Nat.zero_add]
      exact ih

/-- If each of the first L tails contains at least the remaining number of
layers, the total sum of all ranks is at least the L-th triangular number. -/
theorem triangle_le_sum_of_tail_counts (ranks : List Nat) (L : Nat)
    (tails : ∀ j, j < L → L - j ≤
      (ranks.filter (fun h => j < h)).length) :
    triangle L ≤ ranks.sum := by
  induction L generalizing ranks with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    have shifted : ∀ j, j < L → L - j ≤
        ((ranks.map (fun h => h - 1)).filter (fun h => j < h)).length := by
      intro j hj
      rw [pred_tail_count]
      have h := tails (j + 1) (by omega)
      omega
    have low := ih (ranks.map (fun h => h - 1)) shifted
    have first := tails 0 (by omega)
    have layers := pred_sum_add_count ranks
    simp only [triangle]
    omega

/-- Division-free form of the triangular rank bound. -/
theorem rank_sum_of_tail_counts (ranks : List Nat) (L : Nat)
    (tails : ∀ j, j < L → L - j ≤
      (ranks.filter (fun h => j < h)).length) :
    L * (L + 1) ≤ 2 * ranks.sum := by
  rw [← twice_triangle]
  exact Nat.mul_le_mul_left 2 (triangle_le_sum_of_tail_counts ranks L tails)

/-- The strict tail bounds supply one additional complete layer. -/
theorem rank_sum_of_strict_tail_counts (ranks : List Nat) (L : Nat)
    (tails : ∀ j, j ≤ L → L - j <
      (ranks.filter (fun h => j < h)).length) :
    (L + 1) * (L + 2) ≤ 2 * ranks.sum := by
  apply rank_sum_of_tail_counts ranks (L + 1)
  intro j hj
  have h := tails j (by omega)
  omega

end DyadicRankF2f3
