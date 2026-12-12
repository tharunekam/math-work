import PrimeBlockInjection

/-!
# Length restrictions on separated equal-sum prime blocks

The prefix sum and block convention are the unchanged definitions from
`PrimeBlockInjection`, due to the original w9061630 development.  Strict growth
of the odd primes forces the earlier of two separated equal-sum blocks to have
greater length.  Parity strengthens this to a gap of at least two.

These are constraints on individual collisions.  They do not assert the
uniform counting estimate required by the registered Erdős 358 collision H2.
-/

namespace Erdos358PrimeBlocks

open Finset

private theorem collision_weight_eq_sum (a j : ℕ) :
    total (a + j) - total a =
      ∑ i ∈ range j, Nat.nth Nat.Prime (a + i + 1) := by
  simp [total, sum_range_add]

private theorem collision_total_mono : Monotone total := by
  apply monotone_nat_of_le_succ
  intro n
  simp [total, sum_range_succ]

/-- A later separated block of equal weight has strictly smaller length. -/
theorem separated_length_lt {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (heq : total a + total d = total b + total c) :
    d - c < b - a := by
  by_contra! hlen
  have habs : a + (b - a) = b := Nat.add_sub_of_le hab.le
  have hcds : c + (d - c) = d := Nat.add_sub_of_le hcd.le
  have lhs := collision_weight_eq_sum a (b - a)
  have rhs := collision_weight_eq_sum c (d - c)
  rw [habs] at lhs
  rw [hcds] at rhs
  have less : (∑ i ∈ range (b - a), Nat.nth Nat.Prime (a + i + 1)) <
      ∑ i ∈ range (b - a), Nat.nth Nat.Prime (c + i + 1) := by
    apply sum_lt_sum
    · intro i _
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (by omega : a + i + 1 < c + i + 1)).le
    · refine ⟨0, mem_range.mpr (by omega), ?_⟩
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have extension : (∑ i ∈ range (b - a), Nat.nth Nat.Prime (c + i + 1)) ≤
      ∑ i ∈ range (d - c), Nat.nth Nat.Prime (c + i + 1) :=
    sum_le_sum_of_subset (range_mono hlen)
  have unequal : total b - total a < total d - total c := by
    rw [lhs, rhs]
    exact less.trans_le extension
  have first := collision_total_mono hab.le
  have second := collision_total_mono hcd.le
  omega

/-- A prefix of odd primes has the parity of its length. -/
theorem total_mod_two (b : ℕ) : total b % 2 = b % 2 := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    have bound := Nat.add_two_le_nth_prime (b + 1)
    have prime := Nat.prime_nth_prime (b + 1)
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two (by omega)
    have step : total (b + 1) = total b + Nat.nth Nat.Prime (b + 1) := by
      simp [total, sum_range_succ]
    omega

/-- A block's weight and its length have the same parity. -/
theorem block_weight_mod_two (a b : ℕ) (hab : a ≤ b) :
    (total b - total a) % 2 = (b - a) % 2 := by
  have order := collision_total_mono hab
  have first := total_mod_two a
  have second := total_mod_two b
  omega

/-- Equal-weight separated odd-prime blocks differ in length by at least two. -/
theorem separated_length_gap {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (heq : total a + total d = total b + total c) :
    d - c + 2 ≤ b - a := by
  have shorter := separated_length_lt hab hbc hcd heq
  have firstOrder := collision_total_mono hab.le
  have secondOrder := collision_total_mono hcd.le
  have firstParity := block_weight_mod_two a b hab.le
  have secondParity := block_weight_mod_two c d hcd.le
  omega

end Erdos358PrimeBlocks
