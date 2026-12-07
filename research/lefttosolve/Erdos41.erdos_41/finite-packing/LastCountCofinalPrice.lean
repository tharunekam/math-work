module
prelude
public import LastCountThreshold
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.LastCountCofinalPrice

/-- The inverse of the integer counting function increases by at least
one at each index. -/
theorem increasing {count last : Nat → Nat} (inv : LastCountThreshold.Inverse count last)
    (i j : Nat) (h : i < j) : last i < last j := by
  apply Nat.lt_of_not_ge
  intro reverse
  have le := inv.mono _ _ reverse
  rw [inv.exactAt j, inv.exactAt i] at le
  exact Nat.not_le_of_lt h le

/-- Rank cofinality at a coefficient at least one transfers to the
actual integer counting function at the last threshold of each count. -/
theorem counts {count last : Nat → Nat} (inv : LastCountThreshold.Inverse count last)
    (p q : Nat) (ratio : q ≤ p)
    (high : ∀ n, ∃ j, n < j ∧ p * (j + 1)^3 < q * (last j + 1)) (n : Nat) :
    ∃ N, n ≤ N ∧ p * (count N)^3 < q * N := by
  obtain ⟨j,late,bad⟩ := high n
  have grows (k : Nat) : k ≤ last k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (increasing inv k (k+1) (Nat.lt_succ_self k))
  have jump : j^3 + 1 ≤ (j+1)^3 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have gap := Nat.mul_le_mul_left p jump
  rw [Nat.mul_add, Nat.mul_one] at gap bad
  refine ⟨last j, Nat.le_trans (Nat.le_of_lt late) (grows j), ?_⟩
  rw [inv.exactAt]
  omega

end Erdos41.LastCountCofinalPrice
#print axioms Erdos41.LastCountCofinalPrice.increasing
#print axioms Erdos41.LastCountCofinalPrice.counts
