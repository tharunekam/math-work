import Init

/-! An integer form of the dyadic counting lemma. Scaling binary weights to
a common denominator produces a list of coins in decreasing order. Each
later coin divides each earlier coin. -/

namespace DyadicSubtreeCount

/-- Spending one proper divisor of the remaining budget leaves at least half. -/
theorem proper_divisor_gap {coin budget : Nat} (aligned : coin ∣ budget)
    (small : coin < budget) : budget ≤ 2 * (budget - coin) := by
  have divides := Nat.dvd_sub aligned (Nat.dvd_refl coin)
  have fits := Nat.le_of_dvd (show 0 < budget - coin by omega) divides
  omega

/-- The positive gap after spending a list of aligned coins can shrink by at
most a factor of two for each coin. -/
theorem gap_bound (coins : List Nat) (budget : Nat)
    (aligned : ∀ c ∈ coins, c ∣ budget)
    (ordered : coins.Pairwise (fun a b => b ∣ a))
    (below : coins.sum < budget) :
    budget ≤ 2^coins.length * (budget - coins.sum) := by
  induction coins generalizing budget with
  | nil => simp
  | cons coin rest ih =>
    have headDiv := aligned coin (List.mem_cons_self ..)
    have split := List.pairwise_cons.mp ordered
    have sumLt : coin + rest.sum < budget := by simpa using below
    have half := proper_divisor_gap headDiv (show coin < budget by omega)
    have next := ih (budget - coin)
      (fun c hc => Nat.dvd_sub (aligned c (List.mem_cons_of_mem _ hc)) (split.1 c hc))
      split.2 (show rest.sum < budget - coin by omega)
    have residual : budget - coin - rest.sum = budget - (coin + rest.sum) := by omega
    rw [residual] at next
    calc
      budget ≤ 2 * (budget - coin) := half
      _ ≤ 2 * (2^rest.length * (budget - (coin + rest.sum))) := Nat.mul_le_mul_left 2 next
      _ = _ := by simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

/-- If the gap is less than one part in 2^r of the initial budget, more
than r coins were spent. -/
theorem count_above_threshold (coins : List Nat) (budget r : Nat)
    (aligned : ∀ c ∈ coins, c ∣ budget)
    (ordered : coins.Pairwise (fun a b => b ∣ a))
    (below : coins.sum < budget)
    (near : 2^r * (budget - coins.sum) < budget) : r < coins.length := by
  have bound := gap_bound coins budget aligned ordered below
  apply Nat.lt_of_not_ge
  intro short
  have mono : 2^coins.length ≤ 2^r := Nat.pow_le_pow_right (by decide) short
  have impossible := Nat.le_trans bound (Nat.mul_le_mul_right (budget - coins.sum) mono)
  omega

/-- After all coarse coins have been spent, their common divisor still
divides the remaining budget. This gives a count for the fine coins alone. -/
theorem fine_count (fine : List Nat) (budget coarse unit r : Nat)
    (coarseAligned : unit ∣ coarse) (budgetAligned : unit ∣ budget)
    (aligned : ∀ c ∈ fine, c ∣ budget - coarse)
    (ordered : fine.Pairwise (fun a b => b ∣ a))
    (below : coarse + fine.sum < budget)
    (near : 2^r * (budget - (coarse + fine.sum)) < unit) : r < fine.length := by
  have lower := Nat.le_of_dvd (show 0 < budget - coarse by omega)
    (Nat.dvd_sub budgetAligned coarseAligned)
  apply count_above_threshold fine (budget - coarse) r aligned ordered (by omega)
  have residual : budget - coarse - fine.sum = budget - (coarse + fine.sum) := by omega
  rw [residual]
  omega

end DyadicSubtreeCount

#print axioms DyadicSubtreeCount.proper_divisor_gap
#print axioms DyadicSubtreeCount.gap_bound
#print axioms DyadicSubtreeCount.count_above_threshold
#print axioms DyadicSubtreeCount.fine_count
