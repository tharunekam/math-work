module

public import BinomialBudget
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
namespace A154258.Multiplicity

open Finset
open scoped BigOperators

/-- Every binomial coefficient in row n is bounded by n raised to the number
of primes at most n. Each prime-power contribution is at most n. -/
theorem choose_le_prime_product_bound (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    n.choose k ≤ n ^ Nat.primeCounting n := by
  have restricted : (∏ p ∈ Nat.primesLE n, p ^ (n.choose k).factorization p) =
      ∏ p ∈ range (n+1), p ^ (n.choose k).factorization p := by
    apply Finset.prod_subset
    · exact Finset.filter_subset _ _
    · intro p hp hnp
      have hnot : ¬p.Prime := fun hprime =>
        hnp (Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hp),hprime⟩)
      rw [(n.choose k).factorization_eq_zero_of_not_prime hnot,pow_zero]
  calc
    n.choose k = ∏ p ∈ Nat.primesLE n, p ^ (n.choose k).factorization p :=
      (restricted.trans (Nat.prod_pow_factorization_choose n k hk)).symm
    _ ≤ n ^ (Nat.primesLE n).card :=
      Finset.prod_le_pow_card _ _ _ (fun _ _ => Nat.pow_factorization_choose_le hn)
    _ = n ^ Nat.primeCounting n := by rw [Nat.primesLE_card_eq_primeCounting]

theorem row_le_prime_product_bound (n : ℕ) (hn : 0 < n) :
    2^n ≤ (n+1)*n^(Nat.primeCounting n) := by
  calc
    2^n = ∑ k ∈ range (n+1), n.choose k := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _k ∈ range (n+1), n^(Nat.primeCounting n) :=
      Finset.sum_le_sum fun k hk => choose_le_prime_product_bound n k hn
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by simp

theorem integral_prime_scale (m : ℕ) :
    2^m ≤ (Nat.primeCounting (2^m) + 2)*m+1 :=
  Core.dyadic_count_of_binomial_bound m _ (row_le_prime_product_bound (2^m) (Nat.pow_pos (by decide)))

end A154258.Multiplicity

#print axioms A154258.Multiplicity.choose_le_prime_product_bound
#print axioms A154258.Multiplicity.row_le_prime_product_bound
#print axioms A154258.Multiplicity.integral_prime_scale
