module

public import Init.Data.Nat.Sqrt.Lemmas
public import Init.Omega

@[expose] public section

namespace EndpointGapPopulation

/-- Every sufficiently large horizon lies within a factor of sixteen of a
fourth power whose base already reaches the prescribed threshold. -/
theorem quartic_cover {H N : Nat} (hH : max 1 (N ^ 4) ≤ H) :
    ∃ n ≥ N, n ^ 4 ≤ H ∧ H < 16 * n ^ 4 := by
  let s := Nat.sqrt H
  let n := Nat.sqrt s
  have fourth (k : Nat) : k ^ 4 = (k * k) * (k * k) := by
    calc
      k ^ 4 = k ^ 2 * k ^ 2 := Nat.pow_add k 2 2
      _ = _ := by rw [Nat.pow_two]
  have lower : n ^ 4 ≤ H := by
    rw [fourth]
    exact Nat.le_trans (Nat.mul_self_le_mul_self (Nat.sqrt_le s)) (Nat.sqrt_le H)
  have upper : H < (n + 1) ^ 4 := by
    rw [fourth]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt H)
      (Nat.mul_self_le_mul_self (Nat.lt_succ_sqrt s))
  have cutoff : N ^ 4 ≤ H := Nat.le_trans (Nat.le_max_right _ _) hH
  have large : N ≤ n := by
    apply Nat.le_of_not_gt
    intro small
    exact (Nat.not_lt_of_ge cutoff) (Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_left small 4))
  have positive : 0 < n := by
    have hOne : 1 ≤ H := Nat.le_trans (Nat.le_max_left _ _) hH
    by_cases hz : n = 0
    · have bad : H < 1 := by simpa only [hz, Nat.zero_add, Nat.one_pow] using upper
      omega
    · omega
  refine ⟨n, large, lower, ?_⟩
  calc
    H < (n + 1) ^ 4 := upper
    _ ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * n ^ 4 := Nat.mul_pow 2 n 4

#print axioms quartic_cover

end EndpointGapPopulation
